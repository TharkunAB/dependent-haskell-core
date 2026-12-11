{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free hash-consed exporter from kernel-checked Dependent Core
derivations ('HasType', 'HasKind', 'CoHas', 'RCoHas') and @.ohs@ artifacts
into flat DAG Edinburgh LF certificates ('LFDag') verified by 'checkLFDag' and
reflected back into "DHCore.Dep.Typing" by 'reflectLFDagHasType'.

This module has zero dependency on @-package ghc@.

See Note [Flat DAG LF certificates and linear-time checking] and
Note [Flat DAG LF vs MM0] in "DHCore.Dep.Hilbert.LFDagSyntax".
-}
module DHCoreHost.LFDagExport (
    -- * Certificate report and axioms classification
    LFDagReport (..),
    exprContainsEFix,
    axiomsTagForExpr,

    -- * Hash-consed derivation export
    exportHasTypeToLFDag,
    exportHasKindToLFDag,
    exportCoHasToLFDag,
    exportRCoHasToLFDag,

    -- * End-to-end .ohs replay, verification, and reflection
    exportAndVerifyOhsEntry,
    exportAndVerifySuperoptOhsEntry,
    formatLFDagReport,

    -- * Negative tamper helpers
    tamperLFDagDropLast,
    tamperLFDagMutateFirstRule,
    tamperLFDagMutateRule,

    -- * Live self-bootstrapping execution of compiled checkLFDag (.blc / .comb)
    encodeNatBLC,
    encodeBitsBLC,
    encodeLFFamBLC,
    encodeLFDagBLC,
    encodeLFSigBLC,
    unpackCheckLFDagBLC,
    applyCheckLFDagBLC,
    applyCheckLFDagBitsBLC,
    runCompiledCheckLFDagBLC,
    runCompiledCheckLFDagBitsBLC,
    precompileLFSigComb,
    applyCheckLFDagCombPre,
    applyCheckLFDagComb,
) where

import Control.Monad (when)
import DHCore.Dep.Check (CheckRoles, checkedRolesOf, wfSig)
import DHCore.Dep.Env (
    CheckedDefs (..),
    CheckedExt (..),
    ClosedTerm (..),
    EnvMode (Complete),
    TransparentExt (..),
    closeCheckedDefs,
    extendCheckedIn,
    extendTransparentIn,
 )
import DHCore.Dep.Force (derivSize, runtimeTypeSize, wfSigSize)
import DHCore.Dep.Fresh (
    freshBoth,
    freshFlagE,
    freshFlagEs,
    freshFlagK,
    freshFlagTy,
    freshFlagTys,
    freshIndex,
 )
import DHCore.Dep.Hilbert.BetaSyntax (Bit (..))
import DHCore.Dep.Hilbert.LFDagSyntax (
    DagSlot (..),
    LFDag,
    LFDagEntry (..),
    checkDagEntry,
    checkLFDag,
    decodeLFDagBits,
    encodeLFDagBits,
 )
import DHCore.Dep.Hilbert.LFReflect (
    CoreJudgment (..),
    coreSig,
    encodeJudgment,
    reflectLFDagHasType,
 )
import DHCore.Dep.Hilbert.LFReflectSig (
    JudgeRule (..),
    MetaRule (..),
    allJudgeRules,
    allMetaRules,
 )
import DHCore.Dep.Hilbert.LFReflectSyntax (
    SynRule (..),
    decodeSynRule,
    lenSynRules,
    synRuleNat,
 )
import DHCore.Dep.Hilbert.LFSyntax (LFEq (..), LFFam (..), LFKind (..), LFObj (..), LFSig (..), LOEq (..))
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.LocalContext (WfCtx (..))
import DHCore.Dep.Retained (mkRetFun)
import DHCore.Dep.Sig (
    AlgDecl (..),
    Con (..),
    Decl (..),
    Eqn (..),
    FieldsOf (..),
    Is (..),
    Lookup (..),
    LookupAlg (..),
    MultProd (..),
    Sig,
    Slot (..),
    TypeRetKind (..),
    declKind,
    galtTy,
    slotOrder,
 )
import DHCore.Dep.Superopt.Core (SuperoptCoreResult (..), superoptClosedCore, superoptClosedCoreLF)
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    ConSpine (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Repl (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    allTagTmLen,
    altTy,
    applyTyArgs,
    argAt,
    argTy,
    coerRepl,
    instCo,
    instRCo,
    instTm,
    instTy,
    lowerTy,
    reflect,
    reflects,
    repRepl,
    revAppendTys,
    revTys,
    shiftArg,
    shiftArgs,
    shiftCo,
    shiftCos,
    shiftE,
    shiftEs,
    shiftKind,
    shiftRArg,
    shiftRArgs,
    shiftRCo,
    shiftRepl,
    shiftTy,
    shiftTys,
    substCo,
    substCoVar,
    substCos,
    substE,
    substEVar,
    substEs,
    substKind,
    substParams,
    substParamsD,
    substParamsED,
    substParamsEsD,
    substParamsKind,
    substParamsKindD,
    substParamsListD,
    substRArg,
    substRArgs,
    substRCo,
    substRCoVar,
    substTy,
    substTys,
    substVar,
    tConApp,
    tConSpine,
    tagsTmTys,
    tyArgs,
    typeRepl,
    unitBody,
    unmatchableTy,
    unreflect,
    unreflects,
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    Apart (..),
    CoArgs (..),
    CoHas (..),
    Entry (..),
    FieldMultsOk (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    KFields (..),
    LookupEntry (..),
    RCoHas (..),
    RuntimeType (..),
    SlotMultsOk (..),
    SlotsOk (..),
    WfKind (..),
    WfSig,
    relCtx,
    relEntry,
    shiftEntry,
 )
import DHCore.Type (shiftVar, thick)
import DHCoreHost.BLC (
    BLCTerm (..),
    CertMode (..),
    bitsToString,
    parseBLCString,
    readBLCBool,
    unpackBitstream,
 )
import DHCoreHost.CheckedEnv (CheckedEntry (..), CheckedEnv, checkedEnvEntries, checkedEnvSig)
import qualified DHCoreHost.Combinators as Comb
import DHCoreHost.OHS (OhsStatus (..))
import Data.Array (Array, listArray, (!))
import qualified Data.ByteString as BS
import Data.Kind (Type)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Nat.Order.Dependent (Neq (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))

-- ---------------------------------------------------------------------------
-- Shared Peano Nat pool and rule-index tables (single source of truth)
-- ---------------------------------------------------------------------------

natPoolMax :: Int
natPoolMax = 65536

natPool :: Array Int Nat
natPool = listArray (0, natPoolMax) (take (natPoolMax + 1) (iterate Succ Zero))

toSharedNat :: Int -> Nat
toSharedNat !n
    | n <= 0 = Zero
    | n <= natPoolMax = natPool ! n
    | otherwise = go (n - natPoolMax) (natPool ! natPoolMax)
  where
    go !k !acc
        | k <= 0 = acc
        | otherwise = go (k - 1) (Succ acc)

synCount :: Int
synCount = natToInt lenSynRules

metaCount :: Int
metaCount = length allMetaRules

judgeCount :: Int
judgeCount = length allJudgeRules

metaIndexMap :: Map.Map String Int
metaIndexMap = Map.fromList (zip (map show allMetaRules) [synCount ..])

judgeIndexMap :: Map.Map String Int
judgeIndexMap = Map.fromList (zip (map show allJudgeRules) [synCount + metaCount ..])

synRuleId :: SynRule -> Int
synRuleId r = natToInt (synRuleNat r)

metaRuleId :: MetaRule -> Int
metaRuleId r =
    case Map.lookup (show r) metaIndexMap of
        Just i -> i
        Nothing -> error ("LFDagExport: missing MetaRule index for " ++ show r)

judgeRuleId :: JudgeRule -> Int
judgeRuleId r =
    case Map.lookup (show r) judgeIndexMap of
        Just i -> i
        Nothing -> error ("LFDagExport: missing JudgeRule index for " ++ show r)

sigDeclRuleId :: Int -> Int
sigDeclRuleId d = synCount + metaCount + judgeCount + d

lowerReplVal :: Repl
lowerReplVal = Repl unitBody (RANom (CoRefl unitBody)) (ETy unitBody)

-- ---------------------------------------------------------------------------
-- Hash-consed flat DAG builder monad
-- ---------------------------------------------------------------------------

type NodeId = Int

data DagState = DagState
    { dsNext :: !Int
    , dsRev :: ![LFDagEntry]
    , dsMemo :: !(Map.Map (Int, [Int]) Int)
    }

newtype DagM a = DagM {runDagState :: DagState -> Either String (a, DagState)}

instance Functor DagM where
    fmap f (DagM m) = DagM $ \st -> case m st of
        Left err -> Left err
        Right (a, st') -> Right (f a, st')

instance Applicative DagM where
    pure a = DagM (\st -> Right (a, st))
    DagM mf <*> DagM ma = DagM $ \st -> case mf st of
        Left err -> Left err
        Right (f, st1) -> case ma st1 of
            Left err -> Left err
            Right (a, st2) -> Right (f a, st2)

instance Monad DagM where
    DagM ma >>= k = DagM $ \st -> case ma st of
        Left err -> Left err
        Right (a, st1) -> runDagState (k a) st1

failDag :: String -> DagM a
failDag msg = DagM (\_ -> Left msg)

runDagM :: DagM NodeId -> Either String LFDag
runDagM m =
    let st0 = DagState 0 [] Map.empty
     in case runDagState m st0 of
            Left err -> Left err
            Right (rootId, st1) ->
                if rootId == dsNext st1 - 1
                    then Right (reverse (dsRev st1))
                    else
                        -- Ensure the final target derivation is the last entry of the DAG tape.
                        let entries = reverse (dsRev st1)
                         in case drop rootId entries of
                                (rootEntry : _) -> Right (entries ++ [rootEntry])
                                [] -> Left "internal error: rootId out of bounds"

emitRaw :: Int -> [NodeId] -> DagM NodeId
emitRaw !ruleId args = DagM $ \st ->
    let key = (ruleId, args)
     in case Map.lookup key (dsMemo st) of
            Just existing -> Right (existing, st)
            Nothing ->
                let !nid = dsNext st
                    !entry = DagApp (toSharedNat ruleId) (map toSharedNat args)
                    !st' =
                        DagState
                            { dsNext = nid + 1
                            , dsRev = entry : dsRev st
                            , dsMemo = Map.insert key nid (dsMemo st)
                            }
                 in Right (nid, st')

emitSyn :: SynRule -> [NodeId] -> DagM NodeId
emitSyn r = emitRaw (synRuleId r)

emitMeta :: MetaRule -> [NodeId] -> DagM NodeId
emitMeta r = emitRaw (metaRuleId r)

emitJudge :: JudgeRule -> [NodeId] -> DagM NodeId
emitJudge r = emitRaw (judgeRuleId r)

emitSigDecl :: Int -> DagM NodeId
emitSigDecl d = emitRaw (sigDeclRuleId d) []

-- ---------------------------------------------------------------------------
-- Syntax emitters (all 28 Core syntax sorts)
-- ---------------------------------------------------------------------------

emitNat :: Nat -> DagM NodeId
emitNat Zero = emitSyn SZero []
emitNat (Succ n) = do
    nId <- emitNat n
    emitSyn SSucc [nId]

emitBool :: Bool -> DagM NodeId
emitBool False = emitSyn SBoolFalse []
emitBool True = emitSyn SBoolTrue []

emitMayNat :: Maybe Nat -> DagM NodeId
emitMayNat Nothing = emitSyn SMayNatNothing []
emitMayNat (Just n) = do
    nId <- emitNat n
    emitSyn SMayNatJust [nId]

emitMatchFlag :: MatchFlag -> DagM NodeId
emitMatchFlag Matchable = emitSyn SMatchable []
emitMatchFlag Unmatchable = emitSyn SUnmatchable []

emitRetVis :: RetVis -> DagM NodeId
emitRetVis Required = emitSyn SRequired []
emitRetVis Specified = emitSyn SSpecified []
emitRetVis Inferred = emitSyn SInferred []
emitRetVis Dictionary = emitSyn SDictionary []

emitSlotTag :: SlotTag -> DagM NodeId
emitSlotTag TagTm = emitSyn STagTm []
emitSlotTag TagTy = emitSyn STagTy []
emitSlotTag TagTyK = emitSyn STagTyK []
emitSlotTag TagTyArr = emitSyn STagTyArr []
emitSlotTag TagCo = emitSyn STagCo []
emitSlotTag TagPrim = failDag "unsupported SlotTag TagPrim (unboxed primitives outside LF fragment)"

emitSlotTags :: [SlotTag] -> DagM NodeId
emitSlotTags [] = emitSyn SSlotTagsNil []
emitSlotTags (t : ts) = do
    tId <- emitSlotTag t
    tsId <- emitSlotTags ts
    emitSyn SSlotTagsCons [tId, tsId]

emitKind :: Kind -> DagM NodeId
emitKind KType = emitSyn SKType []
emitKind (KTy a) = do
    aId <- emitTy a
    emitSyn SKTy [aId]
emitKind (KFun m k1 k2) = do
    mId <- emitTy m
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    emitSyn SKFun [mId, k1Id, k2Id]
emitKind (KCoFun _ _ _) = failDag "unsupported Kind KCoFun in LF fragment"
emitKind (KUnboxed _) = failDag "unsupported Kind KUnboxed in LF fragment"

emitKinds :: [Kind] -> DagM NodeId
emitKinds [] = emitSyn SKindsNil []
emitKinds (k : ks) = do
    kId <- emitKind k
    ksId <- emitKinds ks
    emitSyn SKindsCons [kId, ksId]

emitTy :: Ty -> DagM NodeId
emitTy TMatchability = emitSyn STMatchability []
emitTy (TVar x) = do
    xId <- emitNat x
    emitSyn STVar [xId]
emitTy (TArr ModeP mf TMultMany a b) = do
    mfId <- emitTy mf
    aId <- emitTy a
    bId <- emitTy b
    emitSyn STArr [mfId, aId, bId]
emitTy (TArr _ _ _ _ _) = failDag "unsupported non-Many TArr multiplicity in LF fragment"
emitTy (TAll ModeP mf k b) = do
    mfId <- emitTy mf
    kId <- emitKind k
    bId <- emitTy b
    emitSyn STAll [mfId, kId, bId]
emitTy (TAll _ _ _ _) = failDag "unsupported logical-mode TAll in LF fragment"
emitTy (TPi ModeP vis TMultMany a b) = do
    visId <- emitRetVis vis
    aId <- emitTy a
    bId <- emitTy b
    emitSyn STPi [visId, aId, bId]
emitTy (TPi _ _ _ _ _) = failDag "unsupported non-Many TPi multiplicity in LF fragment"
emitTy (TCoArr t1 t2 b) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    emitSyn STCoArr [t1Id, t2Id, bId]
emitTy (TCoArrR t1 t2 b) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    emitSyn STCoArrR [t1Id, t2Id, bId]
emitTy (TCon d) = do
    dId <- emitNat d
    emitSyn STCon [dId]
emitTy (TApp f a) = do
    fId <- emitTy f
    aId <- emitTy a
    emitSyn STApp [fId, aId]
emitTy (TPro d i ts fs) = do
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    fsId <- emitTys fs
    emitSyn STPro [dId, iId, tsId, fsId]
emitTy (TTm e) = do
    eId <- emitExpr e
    emitSyn STTm [eId]
emitTy TMultiplicity = failDag "unsupported Ty TMultiplicity in LF fragment"
emitTy TMultOne = failDag "unsupported Ty TMultOne in LF fragment"
emitTy TMultMany = failDag "unsupported Ty TMultMany in LF fragment"
emitTy (TMultMul _ _) = failDag "unsupported Ty TMultMul in LF fragment"
emitTy (TExists _ _ _) = failDag "unsupported Ty TExists in LF fragment"
emitTy (THidden _) = failDag "unsupported Ty THidden in LF fragment"
emitTy (TCApp _ _) = failDag "unsupported Ty TCApp in LF fragment"
emitTy (TCast _ _) = failDag "unsupported Ty TCast in LF fragment"
emitTy (TFam _ _) = failDag "unsupported Ty TFam in LF fragment"
emitTy (TSolo _) = failDag "unsupported Ty TSolo in LF fragment"
emitTy (TPrim _) = failDag "unsupported Ty TPrim in LF fragment"
emitTy TSize = failDag "unsupported Ty TSize in LF fragment"
emitTy TExtSize = failDag "unsupported Ty TExtSize in LF fragment"
emitTy TSize0 = failDag "unsupported Ty TSize0 in LF fragment"
emitTy (TSizeUp _) = failDag "unsupported Ty TSizeUp in LF fragment"
emitTy (TSizeMax _ _) = failDag "unsupported Ty TSizeMax in LF fragment"
emitTy (TSizeFin _) = failDag "unsupported Ty TSizeFin in LF fragment"
emitTy TSizeInfty = failDag "unsupported Ty TSizeInfty in LF fragment"
emitTy (TSizeLt _ _ _) = failDag "unsupported Ty TSizeLt in LF fragment"
emitTy (TSizeLe _ _ _) = failDag "unsupported Ty TSizeLe in LF fragment"
emitTy (TSizeSub _ _) = failDag "unsupported Ty TSizeSub in LF fragment"
emitTy (TDelayed _ _ _) = failDag "unsupported Ty TDelayed in LF fragment"
emitTy (TSizeArr _ _) = failDag "unsupported Ty TSizeArr in LF fragment"

emitTys :: [Ty] -> DagM NodeId
emitTys [] = emitSyn STysNil []
emitTys (t : ts) = do
    tId <- emitTy t
    tsId <- emitTys ts
    emitSyn STysCons [tId, tsId]

emitCo :: Co -> DagM NodeId
emitCo (CoVar x) = do
    xId <- emitNat x
    emitSyn SCoVar [xId]
emitCo (CoRefl t) = do
    tId <- emitTy t
    emitSyn SCoRefl [tId]
emitCo (CoSym c) = do
    cId <- emitCo c
    emitSyn SCoSym [cId]
emitCo (CoTrans c1 c2) = do
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    emitSyn SCoTrans [c1Id, c2Id]
emitCo (CoCon d cs) = do
    dId <- emitNat d
    csId <- emitCos cs
    emitSyn SCoCon [dId, csId]
emitCo (CoApp c1 c2) = do
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    emitSyn SCoApp [c1Id, c2Id]
emitCo (CoPro d i ts cs) = do
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    csId <- emitCos cs
    emitSyn SCoPro [dId, iId, tsId, csId]
emitCo (CoNth k c) = do
    kId <- emitNat k
    cId <- emitCo c
    emitSyn SCoNth [kId, cId]
emitCo (CoArr ModeP mf (CoRefl TMultMany) c1 c2) = do
    mfId <- emitTy mf
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    emitSyn SCoArr [mfId, c1Id, c2Id]
emitCo (CoAll ModeP mf k c) = do
    mfId <- emitTy mf
    kId <- emitKind k
    cId <- emitCo c
    emitSyn SCoAll [mfId, kId, cId]
emitCo (CoFunExt _ _ _ _) = failDag "unsupported CoFunExt in LF fragment"
emitCo other = failDag ("unsupported Co constructor in LF fragment: " ++ take 48 (show other))

emitCos :: [Co] -> DagM NodeId
emitCos [] = emitSyn SCosNil []
emitCos (c : cs) = do
    cId <- emitCo c
    csId <- emitCos cs
    emitSyn SCosCons [cId, csId]

emitRCo :: RCo -> DagM NodeId
emitRCo (RCoVar x) = do
    xId <- emitNat x
    emitSyn SRCoVar [xId]
emitRCo (RCoRefl t) = do
    tId <- emitTy t
    emitSyn SRCoRefl [tId]
emitRCo (RCoSym r) = do
    rId <- emitRCo r
    emitSyn SRCoSym [rId]
emitRCo (RCoTrans r1 r2) = do
    r1Id <- emitRCo r1
    r2Id <- emitRCo r2
    emitSyn SRCoTrans [r1Id, r2Id]
emitRCo (RCoSub c) = do
    cId <- emitCo c
    emitSyn SRCoSub [cId]
emitRCo (RCoNew d ts) = do
    dId <- emitNat d
    tsId <- emitTys ts
    emitSyn SRCoNew [dId, tsId]
emitRCo (RCoArr ModeP mf (CoRefl TMultMany) r1 r2) = do
    mfId <- emitTy mf
    r1Id <- emitRCo r1
    r2Id <- emitRCo r2
    emitSyn SRCoArr [mfId, r1Id, r2Id]
emitRCo (RCoAll ModeP mf k r) = do
    mfId <- emitTy mf
    kId <- emitKind k
    rId <- emitRCo r
    emitSyn SRCoAll [mfId, kId, rId]
emitRCo other = failDag ("unsupported RCo constructor in LF fragment: " ++ take 48 (show other))

emitRArg :: RArg -> DagM NodeId
emitRArg (RANom c) = do
    cId <- emitCo c
    emitSyn SRANom [cId]
emitRArg (RARep r) = do
    rId <- emitRCo r
    emitSyn SRARep [rId]
emitRArg (RAPhant t1 t2) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    emitSyn SRAPhant [t1Id, t2Id]
emitRArg (RASizeOrd _) = failDag "unsupported RArg RASizeOrd in LF fragment"
emitRArg (RASizeSub _) = failDag "unsupported RArg RASizeSub in LF fragment"

emitRArgs :: [RArg] -> DagM NodeId
emitRArgs [] = emitSyn SRArgsNil []
emitRArgs (r : rs) = do
    rId <- emitRArg r
    rsId <- emitRArgs rs
    emitSyn SRArgsCons [rId, rsId]

emitExpr :: Expr -> DagM NodeId
emitExpr (EVar x) = do
    xId <- emitNat x
    emitSyn SEVar [xId]
emitExpr (EMatch m) = do
    mId <- emitMatchFlag m
    emitSyn SEMatch [mId]
emitExpr (ELam ModeP TMultMany a e) = do
    aId <- emitTy a
    eId <- emitExpr e
    emitSyn SELam [aId, eId]
emitExpr (ELamR ModeP vis TMultMany a e) = do
    visId <- emitRetVis vis
    aId <- emitTy a
    eId <- emitExpr e
    emitSyn SELamR [visId, aId, eId]
emitExpr (EApp f e) = do
    fId <- emitExpr f
    eId <- emitExpr e
    emitSyn SEApp [fId, eId]
emitExpr (ETLam ModeP k e) = do
    kId <- emitKind k
    eId <- emitExpr e
    emitSyn SETLam [kId, eId]
emitExpr (ETApp e t) = do
    eId <- emitExpr e
    tId <- emitTy t
    emitSyn SETApp [eId, tId]
emitExpr (ECoLam t1 t2 e) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    eId <- emitExpr e
    emitSyn SECoLam [t1Id, t2Id, eId]
emitExpr (ECoLamR t1 t2 e) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    eId <- emitExpr e
    emitSyn SECoLamR [t1Id, t2Id, eId]
emitExpr (ECoApp f c) = do
    fId <- emitExpr f
    cId <- emitCo c
    emitSyn SECoApp [fId, cId]
emitExpr (ECoAppR f r) = do
    fId <- emitExpr f
    rId <- emitRCo r
    emitSyn SECoAppR [fId, rId]
emitExpr (ECast e c) = do
    eId <- emitExpr e
    cId <- emitCo c
    emitSyn SECast [eId, cId]
emitExpr (ECastR e r) = do
    eId <- emitExpr e
    rId <- emitRCo r
    emitSyn SECastR [eId, rId]
emitExpr (ECon d i ts ord xs kos es) = do
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    ordId <- emitSlotTags ord
    xsId <- emitTys xs
    kosId <- emitRArgs kos
    esId <- emitExprs es
    emitSyn SECon [dId, iId, tsId, ordId, xsId, kosId, esId]
emitExpr (ECaseMatch e r m u) = do
    eId <- emitExpr e
    rId <- emitTy r
    mId <- emitExpr m
    uId <- emitExpr u
    emitSyn SECaseMatch [eId, rId, mId, uId]
emitExpr (ECase TMultMany e r alts) = do
    eId <- emitExpr e
    rId <- emitTy r
    altsId <- emitExprs alts
    emitSyn SECase [eId, rId, altsId]
emitExpr (ECaseR TMultMany i e c r alts) = do
    iId <- emitTy i
    eId <- emitExpr e
    cId <- emitCo c
    rId <- emitTy r
    altsId <- emitExprs alts
    emitSyn SECaseR [iId, eId, cId, rId, altsId]
emitExpr (ELet TMultMany a e b) = do
    aId <- emitTy a
    eId <- emitExpr e
    bId <- emitExpr b
    emitSyn SELet [aId, eId, bId]
emitExpr (EFix a e) = do
    aId <- emitTy a
    eId <- emitExpr e
    emitSyn SEFix [aId, eId]
emitExpr (ETy t) = do
    tId <- emitTy t
    emitSyn SETy [tId]
emitExpr (EAbsurd r c) = do
    rId <- emitTy r
    cId <- emitCo c
    emitSyn SEAbsurd [rId, cId]
emitExpr other = failDag ("unsupported Expr constructor in LF fragment: " ++ take 48 (show other))

emitExprs :: [Expr] -> DagM NodeId
emitExprs [] = emitSyn SExprsNil []
emitExprs (e : es) = do
    eId <- emitExpr e
    esId <- emitExprs es
    emitSyn SExprsCons [eId, esId]

emitRepl :: Repl -> DagM NodeId
emitRepl (Repl t r e) = do
    tId <- emitTy t
    rId <- emitRArg r
    eId <- emitExpr e
    emitSyn SRepl [tId, rId, eId]

emitArg :: Arg -> DagM NodeId
emitArg (ArgTy t) = do
    tId <- emitTy t
    emitSyn SArgTy [tId]
emitArg (ArgCo c) = do
    cId <- emitCo c
    emitSyn SArgCo [cId]

emitArgs :: [Arg] -> DagM NodeId
emitArgs [] = emitSyn SArgsNil []
emitArgs (a : as) = do
    aId <- emitArg a
    asId <- emitArgs as
    emitSyn SArgsCons [aId, asId]

emitEntry :: Entry -> DagM NodeId
emitEntry (EType k) = do
    kId <- emitKind k
    emitSyn SEType [kId]
emitEntry (ETerm a) = do
    aId <- emitTy a
    emitSyn SETerm [aId]
emitEntry (ERet a) = do
    aId <- emitTy a
    emitSyn SERet [aId]
emitEntry (ECoer t1 t2) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    emitSyn SECoer [t1Id, t2Id]
emitEntry (ECoerR t1 t2) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    emitSyn SECoerR [t1Id, t2Id]
emitEntry (ETypeR a) = do
    aId <- emitTy a
    emitSyn SETypeR [aId]
emitEntry (ESizeOrd _) = failDag "unsupported Entry ESizeOrd in LF fragment"
emitEntry (ESizeSub _ _) = failDag "unsupported Entry ESizeSub in LF fragment"

emitCtx :: [Entry] -> DagM NodeId
emitCtx [] = emitSyn SCtxNil []
emitCtx (en : g) = do
    enId <- emitEntry en
    gId <- emitCtx g
    emitSyn SCtxCons [enId, gId]

fieldMultToBool :: Ty -> Maybe Bool
fieldMultToBool TMultMany = Just False
fieldMultToBool TMultOne = Just True
fieldMultToBool _ = Nothing

emitSlot :: Slot -> DagM NodeId
emitSlot (SEx k) = do
    kId <- emitKind k
    emitSyn SSEx [kId]
emitSlot (SEq (MkEqn l rt)) = do
    lId <- emitTy l
    rtId <- emitTy rt
    emitSyn SSEq [lId, rtId]
emitSlot (SEqR (MkEqn l rt)) = do
    lId <- emitTy l
    rtId <- emitTy rt
    emitSyn SSEqR [lId, rtId]
emitSlot (SField mp f)
    | Just b <- fieldMultToBool mp = do
        mId <- emitBool b
        fId <- emitTy f
        emitSyn SSField [mId, fId]
emitSlot (SField _ _) = failDag "unsupported SField multiplicity in LF fragment"
emitSlot (SPrimField _) = failDag "unsupported Slot SPrimField in LF fragment"
emitSlot (SSizeOrd _ _ _ _) = failDag "unsupported Slot SSizeOrd in LF fragment"

emitSlots :: [Slot] -> DagM NodeId
emitSlots [] = emitSyn SSlotsNil []
emitSlots (s : ss) = do
    sId <- emitSlot s
    ssId <- emitSlots ss
    emitSyn SSlotsCons [sId, ssId]

emitCon :: Con -> DagM NodeId
emitCon (MkCon slots) = do
    sId <- emitSlots slots
    emitSyn SMkCon [sId]

emitCons :: [Con] -> DagM NodeId
emitCons [] = emitSyn SConsNil []
emitCons (c : cs) = do
    cId <- emitCon c
    csId <- emitCons cs
    emitSyn SConsCons [cId, csId]

emitDecl :: Decl -> DagM NodeId
emitDecl (MkDecl ks cs) = do
    ksId <- emitKinds ks
    csId <- emitCons cs
    emitSyn SMkDecl [ksId, csId]
emitDecl (MkCoDecl _ _) = failDag "unsupported Decl MkCoDecl in LF fragment"
emitDecl (MkNewDecl ks rep) = do
    ksId <- emitKinds ks
    repId <- emitTy rep
    emitSyn SMkNewDecl [ksId, repId]
emitDecl (MkFamilyDecl _ _ _) = failDag "unsupported Decl MkFamilyDecl in LF fragment"

-- ---------------------------------------------------------------------------
-- Relational meta-operation emitters (all 268 MetaRules in LFReflectSig)
-- ---------------------------------------------------------------------------

emitShiftVar :: Nat -> Nat -> DagM (NodeId, Nat)
emitShiftVar Zero x = do
    xId <- emitNat x
    nid <- emitMeta MShiftVarZero [xId]
    pure (nid, Succ x)
emitShiftVar (Succ c) Zero = do
    cId <- emitNat c
    nid <- emitMeta MShiftVarSuccZero [cId]
    pure (nid, Zero)
emitShiftVar (Succ c) (Succ x) = do
    (pId, y) <- emitShiftVar c x
    cId <- emitNat c
    xId <- emitNat x
    yId <- emitNat y
    nid <- emitMeta MShiftVarSuccSucc [cId, xId, yId, pId]
    pure (nid, Succ y)

emitThick :: Nat -> Nat -> DagM (NodeId, Maybe Nat)
emitThick Zero Zero = do
    nid <- emitMeta MThickZeroZero []
    pure (nid, Nothing)
emitThick Zero (Succ x) = do
    xId <- emitNat x
    nid <- emitMeta MThickZeroSucc [xId]
    pure (nid, Just x)
emitThick (Succ c) Zero = do
    cId <- emitNat c
    nid <- emitMeta MThickSuccZero [cId]
    pure (nid, Just Zero)
emitThick (Succ c) (Succ x) = do
    (pId, m) <- emitThick c x
    cId <- emitNat c
    xId <- emitNat x
    case m of
        Just y -> do
            yId <- emitNat y
            nid <- emitMeta MThickSuccSuccJust [cId, xId, yId, pId]
            pure (nid, Just (Succ y))
        Nothing -> do
            nid <- emitMeta MThickSuccSuccNothing [cId, xId, pId]
            pure (nid, Nothing)

emitShiftKind :: Nat -> Kind -> DagM (NodeId, Kind)
emitShiftKind c KType = do
    cId <- emitNat c
    nid <- emitMeta MShiftKindType [cId]
    pure (nid, KType)
emitShiftKind c (KTy t) = do
    (pId, t') <- emitShiftTy c t
    cId <- emitNat c
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MShiftKindTy [cId, tId, t'Id, pId]
    pure (nid, KTy t')
emitShiftKind c (KFun m k1 k2) = do
    (pm, m') <- emitShiftTy c m
    (pk1, k1') <- emitShiftKind c k1
    (pk2, k2') <- emitShiftKind (Succ c) k2
    cId <- emitNat c
    mId <- emitTy m
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    m'Id <- emitTy m'
    k1'Id <- emitKind k1'
    k2'Id <- emitKind k2'
    nid <- emitMeta MShiftKindFun [cId, mId, k1Id, k2Id, m'Id, k1'Id, k2'Id, pm, pk1, pk2]
    pure (nid, KFun m' k1' k2')
emitShiftKind _ other = failDag ("unsupported Kind in shiftKind: " ++ take 48 (show other))

emitShiftTy :: Nat -> Ty -> DagM (NodeId, Ty)
emitShiftTy c TMatchability = do
    cId <- emitNat c
    nid <- emitMeta MShiftTyMatchability [cId]
    pure (nid, TMatchability)
emitShiftTy c (TVar x) = do
    (pId, y) <- emitShiftVar c x
    cId <- emitNat c
    xId <- emitNat x
    yId <- emitNat y
    nid <- emitMeta MShiftTyVar [cId, xId, yId, pId]
    pure (nid, TVar y)
emitShiftTy c (TArr ModeP mf TMultMany a b) = do
    (pmf, mf') <- emitShiftTy c mf
    (pa, a') <- emitShiftTy c a
    (pb, b') <- emitShiftTy c b
    cId <- emitNat c
    mfId <- emitTy mf
    aId <- emitTy a
    bId <- emitTy b
    mf'Id <- emitTy mf'
    a'Id <- emitTy a'
    b'Id <- emitTy b'
    nid <- emitMeta MShiftTyArr [cId, mfId, aId, bId, mf'Id, a'Id, b'Id, pmf, pa, pb]
    pure (nid, TArr ModeP mf' TMultMany a' b')
emitShiftTy c (TAll ModeP mf k b) = do
    (pmf, mf') <- emitShiftTy c mf
    (pk, k') <- emitShiftKind c k
    (pb, b') <- emitShiftTy (Succ c) b
    cId <- emitNat c
    mfId <- emitTy mf
    kId <- emitKind k
    bId <- emitTy b
    mf'Id <- emitTy mf'
    k'Id <- emitKind k'
    b'Id <- emitTy b'
    nid <- emitMeta MShiftTyAll [cId, mfId, kId, bId, mf'Id, k'Id, b'Id, pmf, pk, pb]
    pure (nid, TAll ModeP mf' k' b')
emitShiftTy c (TPi ModeP vis TMultMany a b) = do
    (pa, a') <- emitShiftTy c a
    (pb, b') <- emitShiftTy (Succ c) b
    cId <- emitNat c
    visId <- emitRetVis vis
    aId <- emitTy a
    bId <- emitTy b
    a'Id <- emitTy a'
    b'Id <- emitTy b'
    nid <- emitMeta MShiftTyPi [cId, visId, aId, bId, a'Id, b'Id, pa, pb]
    pure (nid, TPi ModeP vis TMultMany a' b')
emitShiftTy c (TCoArr t1 t2 b) = do
    (p1, t1') <- emitShiftTy c t1
    (p2, t2') <- emitShiftTy c t2
    (pb, b') <- emitShiftTy (Succ c) b
    cId <- emitNat c
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    t1'Id <- emitTy t1'
    t2'Id <- emitTy t2'
    b'Id <- emitTy b'
    nid <- emitMeta MShiftTyCoArr [cId, t1Id, t2Id, bId, t1'Id, t2'Id, b'Id, p1, p2, pb]
    pure (nid, TCoArr t1' t2' b')
emitShiftTy c (TCoArrR t1 t2 b) = do
    (p1, t1') <- emitShiftTy c t1
    (p2, t2') <- emitShiftTy c t2
    (pb, b') <- emitShiftTy (Succ c) b
    cId <- emitNat c
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    t1'Id <- emitTy t1'
    t2'Id <- emitTy t2'
    b'Id <- emitTy b'
    nid <- emitMeta MShiftTyCoArrR [cId, t1Id, t2Id, bId, t1'Id, t2'Id, b'Id, p1, p2, pb]
    pure (nid, TCoArrR t1' t2' b')
emitShiftTy c (TCon d) = do
    cId <- emitNat c
    dId <- emitNat d
    nid <- emitMeta MShiftTyCon [cId, dId]
    pure (nid, TCon d)
emitShiftTy c (TApp f a) = do
    (pf, f') <- emitShiftTy c f
    (pa, a') <- emitShiftTy c a
    cId <- emitNat c
    fId <- emitTy f
    aId <- emitTy a
    f'Id <- emitTy f'
    a'Id <- emitTy a'
    nid <- emitMeta MShiftTyApp [cId, fId, aId, f'Id, a'Id, pf, pa]
    pure (nid, TApp f' a')
emitShiftTy c (TPro d i ts fs) = do
    (pts, ts') <- emitShiftTys c ts
    (pfs, fs') <- emitShiftTys c fs
    cId <- emitNat c
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    fsId <- emitTys fs
    ts'Id <- emitTys ts'
    fs'Id <- emitTys fs'
    nid <- emitMeta MShiftTyPro [cId, dId, iId, tsId, fsId, ts'Id, fs'Id, pts, pfs]
    pure (nid, TPro d i ts' fs')
emitShiftTy c (TTm e) = do
    (pe, e') <- emitShiftE c e
    cId <- emitNat c
    eId <- emitExpr e
    e'Id <- emitExpr e'
    nid <- emitMeta MShiftTyTm [cId, eId, e'Id, pe]
    pure (nid, TTm e')
emitShiftTy _ other = failDag ("unsupported Ty in shiftTy: " ++ take 48 (show other))

emitShiftTys :: Nat -> [Ty] -> DagM (NodeId, [Ty])
emitShiftTys c [] = do
    cId <- emitNat c
    nid <- emitMeta MShiftTysNil [cId]
    pure (nid, [])
emitShiftTys c (t : ts) = do
    (pt, t') <- emitShiftTy c t
    (pts, ts') <- emitShiftTys c ts
    cId <- emitNat c
    tId <- emitTy t
    tsId <- emitTys ts
    t'Id <- emitTy t'
    ts'Id <- emitTys ts'
    nid <- emitMeta MShiftTysCons [cId, tId, tsId, t'Id, ts'Id, pt, pts]
    pure (nid, t' : ts')

emitShiftCo :: Nat -> Co -> DagM (NodeId, Co)
emitShiftCo c (CoVar x) = do
    (px, y) <- emitShiftVar c x
    cId <- emitNat c
    xId <- emitNat x
    yId <- emitNat y
    nid <- emitMeta MShiftCoVar [cId, xId, yId, px]
    pure (nid, CoVar y)
emitShiftCo c (CoRefl t) = do
    (pt, t') <- emitShiftTy c t
    cId <- emitNat c
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MShiftCoRefl [cId, tId, t'Id, pt]
    pure (nid, CoRefl t')
emitShiftCo c (CoSym co) = do
    (pc, co') <- emitShiftCo c co
    cId <- emitNat c
    coId <- emitCo co
    co'Id <- emitCo co'
    nid <- emitMeta MShiftCoSym [cId, coId, co'Id, pc]
    pure (nid, CoSym co')
emitShiftCo c (CoTrans c1 c2) = do
    (p1, c1') <- emitShiftCo c c1
    (p2, c2') <- emitShiftCo c c2
    cId <- emitNat c
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    c1'Id <- emitCo c1'
    c2'Id <- emitCo c2'
    nid <- emitMeta MShiftCoTrans [cId, c1Id, c2Id, c1'Id, c2'Id, p1, p2]
    pure (nid, CoTrans c1' c2')
emitShiftCo c (CoCon d cs) = do
    (pcs, cs') <- emitShiftCos c cs
    cId <- emitNat c
    dId <- emitNat d
    csId <- emitCos cs
    cs'Id <- emitCos cs'
    nid <- emitMeta MShiftCoCon [cId, dId, csId, cs'Id, pcs]
    pure (nid, CoCon d cs')
emitShiftCo c (CoApp c1 c2) = do
    (p1, c1') <- emitShiftCo c c1
    (p2, c2') <- emitShiftCo c c2
    cId <- emitNat c
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    c1'Id <- emitCo c1'
    c2'Id <- emitCo c2'
    nid <- emitMeta MShiftCoApp [cId, c1Id, c2Id, c1'Id, c2'Id, p1, p2]
    pure (nid, CoApp c1' c2')
emitShiftCo c (CoPro d i ts cs) = do
    (pts, ts') <- emitShiftTys c ts
    (pcs, cs') <- emitShiftCos c cs
    cId <- emitNat c
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    csId <- emitCos cs
    ts'Id <- emitTys ts'
    cs'Id <- emitCos cs'
    nid <- emitMeta MShiftCoPro [cId, dId, iId, tsId, csId, ts'Id, cs'Id, pts, pcs]
    pure (nid, CoPro d i ts' cs')
emitShiftCo c (CoNth k co) = do
    (pc, co') <- emitShiftCo c co
    cId <- emitNat c
    kId <- emitNat k
    coId <- emitCo co
    co'Id <- emitCo co'
    nid <- emitMeta MShiftCoNth [cId, kId, coId, co'Id, pc]
    pure (nid, CoNth k co')
emitShiftCo c (CoArr ModeP mf (CoRefl TMultMany) c1 c2) = do
    (pmf, mf') <- emitShiftTy c mf
    (p1, c1') <- emitShiftCo c c1
    (p2, c2') <- emitShiftCo c c2
    cId <- emitNat c
    mfId <- emitTy mf
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    mf'Id <- emitTy mf'
    c1'Id <- emitCo c1'
    c2'Id <- emitCo c2'
    nid <- emitMeta MShiftCoArr [cId, mfId, c1Id, c2Id, mf'Id, c1'Id, c2'Id, pmf, p1, p2]
    pure (nid, CoArr ModeP mf' (CoRefl TMultMany) c1' c2')
emitShiftCo c (CoAll ModeP mf k co) = do
    (pmf, mf') <- emitShiftTy c mf
    (pk, k') <- emitShiftKind c k
    (pc, co') <- emitShiftCo (Succ c) co
    cId <- emitNat c
    mfId <- emitTy mf
    kId <- emitKind k
    coId <- emitCo co
    mf'Id <- emitTy mf'
    k'Id <- emitKind k'
    co'Id <- emitCo co'
    nid <- emitMeta MShiftCoAll [cId, mfId, kId, coId, mf'Id, k'Id, co'Id, pmf, pk, pc]
    pure (nid, CoAll ModeP mf' k' co')
emitShiftCo _ other = failDag ("unsupported Co in shiftCo: " ++ take 48 (show other))

emitShiftCos :: Nat -> [Co] -> DagM (NodeId, [Co])
emitShiftCos c [] = do
    cId <- emitNat c
    nid <- emitMeta MShiftCosNil [cId]
    pure (nid, [])
emitShiftCos c (co : cos) = do
    (p1, co') <- emitShiftCo c co
    (p2, cos') <- emitShiftCos c cos
    cId <- emitNat c
    coId <- emitCo co
    cosId <- emitCos cos
    co'Id <- emitCo co'
    cos'Id <- emitCos cos'
    nid <- emitMeta MShiftCosCons [cId, coId, cosId, co'Id, cos'Id, p1, p2]
    pure (nid, co' : cos')

emitShiftRCo :: Nat -> RCo -> DagM (NodeId, RCo)
emitShiftRCo c (RCoVar x) = do
    (px, y) <- emitShiftVar c x
    cId <- emitNat c
    xId <- emitNat x
    yId <- emitNat y
    nid <- emitMeta MShiftRCoVar [cId, xId, yId, px]
    pure (nid, RCoVar y)
emitShiftRCo c (RCoRefl t) = do
    (pt, t') <- emitShiftTy c t
    cId <- emitNat c
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MShiftRCoRefl [cId, tId, t'Id, pt]
    pure (nid, RCoRefl t')
emitShiftRCo c (RCoSym r) = do
    (pr, r') <- emitShiftRCo c r
    cId <- emitNat c
    rId <- emitRCo r
    r'Id <- emitRCo r'
    nid <- emitMeta MShiftRCoSym [cId, rId, r'Id, pr]
    pure (nid, RCoSym r')
emitShiftRCo c (RCoTrans r1 r2) = do
    (p1, r1') <- emitShiftRCo c r1
    (p2, r2') <- emitShiftRCo c r2
    cId <- emitNat c
    r1Id <- emitRCo r1
    r2Id <- emitRCo r2
    r1'Id <- emitRCo r1'
    r2'Id <- emitRCo r2'
    nid <- emitMeta MShiftRCoTrans [cId, r1Id, r2Id, r1'Id, r2'Id, p1, p2]
    pure (nid, RCoTrans r1' r2')
emitShiftRCo c (RCoSub co) = do
    (pc, co') <- emitShiftCo c co
    cId <- emitNat c
    coId <- emitCo co
    co'Id <- emitCo co'
    nid <- emitMeta MShiftRCoSub [cId, coId, co'Id, pc]
    pure (nid, RCoSub co')
emitShiftRCo c (RCoNew d ts) = do
    (pts, ts') <- emitShiftTys c ts
    cId <- emitNat c
    dId <- emitNat d
    tsId <- emitTys ts
    ts'Id <- emitTys ts'
    nid <- emitMeta MShiftRCoNew [cId, dId, tsId, ts'Id, pts]
    pure (nid, RCoNew d ts')
emitShiftRCo c (RCoArr ModeP mf (CoRefl TMultMany) r1 r2) = do
    (pmf, mf') <- emitShiftTy c mf
    (p1, r1') <- emitShiftRCo c r1
    (p2, r2') <- emitShiftRCo c r2
    cId <- emitNat c
    mfId <- emitTy mf
    r1Id <- emitRCo r1
    r2Id <- emitRCo r2
    mf'Id <- emitTy mf'
    r1'Id <- emitRCo r1'
    r2'Id <- emitRCo r2'
    nid <- emitMeta MShiftRCoArr [cId, mfId, r1Id, r2Id, mf'Id, r1'Id, r2'Id, pmf, p1, p2]
    pure (nid, RCoArr ModeP mf' (CoRefl TMultMany) r1' r2')
emitShiftRCo c (RCoAll ModeP mf k r) = do
    (pmf, mf') <- emitShiftTy c mf
    (pk, k') <- emitShiftKind c k
    (pr, r') <- emitShiftRCo (Succ c) r
    cId <- emitNat c
    mfId <- emitTy mf
    kId <- emitKind k
    rId <- emitRCo r
    mf'Id <- emitTy mf'
    k'Id <- emitKind k'
    r'Id <- emitRCo r'
    nid <- emitMeta MShiftRCoAll [cId, mfId, kId, rId, mf'Id, k'Id, r'Id, pmf, pk, pr]
    pure (nid, RCoAll ModeP mf' k' r')
emitShiftRCo _ other = failDag ("unsupported RCo in shiftRCo: " ++ take 48 (show other))

emitShiftRArg :: Nat -> RArg -> DagM (NodeId, RArg)
emitShiftRArg c (RANom co) = do
    (pc, co') <- emitShiftCo c co
    cId <- emitNat c
    coId <- emitCo co
    co'Id <- emitCo co'
    nid <- emitMeta MShiftRArgNom [cId, coId, co'Id, pc]
    pure (nid, RANom co')
emitShiftRArg c (RARep r) = do
    (pr, r') <- emitShiftRCo c r
    cId <- emitNat c
    rId <- emitRCo r
    r'Id <- emitRCo r'
    nid <- emitMeta MShiftRArgRep [cId, rId, r'Id, pr]
    pure (nid, RARep r')
emitShiftRArg c (RAPhant t1 t2) = do
    (p1, t1') <- emitShiftTy c t1
    (p2, t2') <- emitShiftTy c t2
    cId <- emitNat c
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    t1'Id <- emitTy t1'
    t2'Id <- emitTy t2'
    nid <- emitMeta MShiftRArgPhant [cId, t1Id, t2Id, t1'Id, t2'Id, p1, p2]
    pure (nid, RAPhant t1' t2')
emitShiftRArg _ (RASizeOrd _) = failDag "unsupported shiftRArg RASizeOrd in LF fragment"
emitShiftRArg _ (RASizeSub _) = failDag "unsupported shiftRArg RASizeSub in LF fragment"

emitShiftRArgs :: Nat -> [RArg] -> DagM (NodeId, [RArg])
emitShiftRArgs c [] = do
    cId <- emitNat c
    nid <- emitMeta MShiftRArgsNil [cId]
    pure (nid, [])
emitShiftRArgs c (r : rs) = do
    (p1, r') <- emitShiftRArg c r
    (p2, rs') <- emitShiftRArgs c rs
    cId <- emitNat c
    rId <- emitRArg r
    rsId <- emitRArgs rs
    r'Id <- emitRArg r'
    rs'Id <- emitRArgs rs'
    nid <- emitMeta MShiftRArgsCons [cId, rId, rsId, r'Id, rs'Id, p1, p2]
    pure (nid, r' : rs')

emitShiftE :: Nat -> Expr -> DagM (NodeId, Expr)
emitShiftE c (EMatch m) = do
    cId <- emitNat c
    mId <- emitMatchFlag m
    nid <- emitMeta MShiftEMatch [cId, mId]
    pure (nid, EMatch m)
emitShiftE c (EVar x) = do
    (px, y) <- emitShiftVar c x
    cId <- emitNat c
    xId <- emitNat x
    yId <- emitNat y
    nid <- emitMeta MShiftEVar [cId, xId, yId, px]
    pure (nid, EVar y)
emitShiftE c (EApp f a) = do
    (pf, f') <- emitShiftE c f
    (pa, a') <- emitShiftE c a
    cId <- emitNat c
    fId <- emitExpr f
    aId <- emitExpr a
    f'Id <- emitExpr f'
    a'Id <- emitExpr a'
    nid <- emitMeta MShiftEApp [cId, fId, aId, f'Id, a'Id, pf, pa]
    pure (nid, EApp f' a')
emitShiftE c (ETApp e t) = do
    (pe, e') <- emitShiftE c e
    (pt, t') <- emitShiftTy c t
    cId <- emitNat c
    eId <- emitExpr e
    tId <- emitTy t
    e'Id <- emitExpr e'
    t'Id <- emitTy t'
    nid <- emitMeta MShiftETApp [cId, eId, tId, e'Id, t'Id, pe, pt]
    pure (nid, ETApp e' t')
emitShiftE c (ECon d i ts ord xs kos es) = do
    (pts, ts') <- emitShiftTys c ts
    (pxs, xs') <- emitShiftTys c xs
    (pkos, kos') <- emitShiftRArgs c kos
    (pes, es') <- emitShiftEs c es
    cId <- emitNat c
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    ordId <- emitSlotTags ord
    xsId <- emitTys xs
    kosId <- emitRArgs kos
    esId <- emitExprs es
    ts'Id <- emitTys ts'
    xs'Id <- emitTys xs'
    kos'Id <- emitRArgs kos'
    es'Id <- emitExprs es'
    nid <- emitMeta MShiftECon [cId, dId, iId, tsId, ordId, xsId, kosId, esId, ts'Id, xs'Id, kos'Id, es'Id, pts, pxs, pkos, pes]
    pure (nid, ECon d i ts' ord xs' kos' es')
emitShiftE c (ETy t) = do
    (pt, t') <- emitShiftTy c t
    cId <- emitNat c
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MShiftETy [cId, tId, t'Id, pt]
    pure (nid, ETy t')
emitShiftE _ other = failDag ("unsupported Expr in type-level shiftE: " ++ take 48 (show other))

emitShiftEs :: Nat -> [Expr] -> DagM (NodeId, [Expr])
emitShiftEs c [] = do
    cId <- emitNat c
    nid <- emitMeta MShiftEsNil [cId]
    pure (nid, [])
emitShiftEs c (e : es) = do
    (p1, e') <- emitShiftE c e
    (p2, es') <- emitShiftEs c es
    cId <- emitNat c
    eId <- emitExpr e
    esId <- emitExprs es
    e'Id <- emitExpr e'
    es'Id <- emitExprs es'
    nid <- emitMeta MShiftEsCons [cId, eId, esId, e'Id, es'Id, p1, p2]
    pure (nid, e' : es')

emitShiftRepl :: Nat -> Repl -> DagM (NodeId, Repl)
emitShiftRepl c (Repl t r e) = do
    (pt, t') <- emitShiftTy c t
    (pr, r') <- emitShiftRArg c r
    (pe, e') <- emitShiftE c e
    cId <- emitNat c
    tId <- emitTy t
    rId <- emitRArg r
    eId <- emitExpr e
    t'Id <- emitTy t'
    r'Id <- emitRArg r'
    e'Id <- emitExpr e'
    nid <- emitMeta MShiftRepl [cId, tId, rId, eId, t'Id, r'Id, e'Id, pt, pr, pe]
    pure (nid, Repl t' r' e')

emitShiftArg :: Nat -> Arg -> DagM (NodeId, Arg)
emitShiftArg c (ArgTy t) = do
    (pt, t') <- emitShiftTy c t
    cId <- emitNat c
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MShiftArgTy [cId, tId, t'Id, pt]
    pure (nid, ArgTy t')
emitShiftArg c (ArgCo co) = do
    (pc, co') <- emitShiftCo c co
    cId <- emitNat c
    coId <- emitCo co
    co'Id <- emitCo co'
    nid <- emitMeta MShiftArgCo [cId, coId, co'Id, pc]
    pure (nid, ArgCo co')

emitShiftArgs :: Nat -> [Arg] -> DagM (NodeId, [Arg])
emitShiftArgs c [] = do
    cId <- emitNat c
    nid <- emitMeta MShiftArgsNil [cId]
    pure (nid, [])
emitShiftArgs c (a : as) = do
    (p1, a') <- emitShiftArg c a
    (p2, as') <- emitShiftArgs c as
    cId <- emitNat c
    aId <- emitArg a
    asId <- emitArgs as
    a'Id <- emitArg a'
    as'Id <- emitArgs as'
    nid <- emitMeta MShiftArgsCons [cId, aId, asId, a'Id, as'Id, p1, p2]
    pure (nid, a' : as')

emitShiftEntry :: Nat -> Entry -> DagM (NodeId, Entry)
emitShiftEntry c (EType k) = do
    (pk, k') <- emitShiftKind c k
    cId <- emitNat c
    kId <- emitKind k
    k'Id <- emitKind k'
    nid <- emitMeta MShiftEntryType [cId, kId, k'Id, pk]
    pure (nid, EType k')
emitShiftEntry c (ETerm a) = do
    (pa, a') <- emitShiftTy c a
    cId <- emitNat c
    aId <- emitTy a
    a'Id <- emitTy a'
    nid <- emitMeta MShiftEntryTerm [cId, aId, a'Id, pa]
    pure (nid, ETerm a')
emitShiftEntry c (ERet a) = do
    (pa, a') <- emitShiftTy c a
    cId <- emitNat c
    aId <- emitTy a
    a'Id <- emitTy a'
    nid <- emitMeta MShiftEntryRet [cId, aId, a'Id, pa]
    pure (nid, ERet a')
emitShiftEntry c (ECoer t1 t2) = do
    (p1, t1') <- emitShiftTy c t1
    (p2, t2') <- emitShiftTy c t2
    cId <- emitNat c
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    t1'Id <- emitTy t1'
    t2'Id <- emitTy t2'
    nid <- emitMeta MShiftEntryCoer [cId, t1Id, t2Id, t1'Id, t2'Id, p1, p2]
    pure (nid, ECoer t1' t2')
emitShiftEntry c (ECoerR t1 t2) = do
    (p1, t1') <- emitShiftTy c t1
    (p2, t2') <- emitShiftTy c t2
    cId <- emitNat c
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    t1'Id <- emitTy t1'
    t2'Id <- emitTy t2'
    nid <- emitMeta MShiftEntryCoerR [cId, t1Id, t2Id, t1'Id, t2'Id, p1, p2]
    pure (nid, ECoerR t1' t2')
emitShiftEntry c (ETypeR a) = do
    (pa, a') <- emitShiftTy c a
    cId <- emitNat c
    aId <- emitTy a
    a'Id <- emitTy a'
    nid <- emitMeta MShiftEntryTypeR [cId, aId, a'Id, pa]
    pure (nid, ETypeR a')
emitShiftEntry _ (ESizeOrd _) = failDag "unsupported Entry ESizeOrd in LF fragment"
emitShiftEntry _ (ESizeSub _ _) = failDag "unsupported Entry ESizeSub in LF fragment"

emitSubstVar :: Repl -> Maybe Nat -> DagM (NodeId, Ty)
emitSubstVar s (Just y) = do
    sId <- emitRepl s
    yId <- emitNat y
    nid <- emitMeta MSubstVarJust [sId, yId]
    pure (nid, TVar y)
emitSubstVar (Repl t r e) Nothing = do
    tId <- emitTy t
    rId <- emitRArg r
    eId <- emitExpr e
    nid <- emitMeta MSubstVarNothing [tId, rId, eId]
    pure (nid, t)

emitSubstKind :: Nat -> Repl -> Kind -> DagM (NodeId, Kind)
emitSubstKind c s KType = do
    cId <- emitNat c
    sId <- emitRepl s
    nid <- emitMeta MSubstKindType [cId, sId]
    pure (nid, KType)
emitSubstKind c s (KTy t) = do
    (pt, t') <- emitSubstTy c s t
    cId <- emitNat c
    sId <- emitRepl s
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MSubstKindTy [cId, sId, tId, t'Id, pt]
    pure (nid, KTy t')
emitSubstKind c s (KFun m k1 k2) = do
    (psr, s') <- emitShiftRepl Zero s
    (pm, m') <- emitSubstTy c s m
    (pk1, k1') <- emitSubstKind c s k1
    (pk2, k2') <- emitSubstKind (Succ c) s' k2
    cId <- emitNat c
    sId <- emitRepl s
    s'Id <- emitRepl s'
    mId <- emitTy m
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    m'Id <- emitTy m'
    k1'Id <- emitKind k1'
    k2'Id <- emitKind k2'
    nid <- emitMeta MSubstKindFun [cId, sId, s'Id, mId, k1Id, k2Id, m'Id, k1'Id, k2'Id, psr, pm, pk1, pk2]
    pure (nid, KFun m' k1' k2')
emitSubstKind _ _ other = failDag ("unsupported Kind in substKind: " ++ take 48 (show other))

emitSubstTy :: Nat -> Repl -> Ty -> DagM (NodeId, Ty)
emitSubstTy c s TMatchability = do
    cId <- emitNat c
    sId <- emitRepl s
    nid <- emitMeta MSubstTyMatchability [cId, sId]
    pure (nid, TMatchability)
emitSubstTy c s (TVar x) = do
    (pth, mn) <- emitThick c x
    (psv, res) <- emitSubstVar s mn
    cId <- emitNat c
    sId <- emitRepl s
    xId <- emitNat x
    mnId <- emitMayNat mn
    resId <- emitTy res
    nid <- emitMeta MSubstTyVar [cId, sId, xId, mnId, resId, pth, psv]
    pure (nid, res)
emitSubstTy c s (TArr ModeP mf TMultMany a b) = do
    (pmf, mf') <- emitSubstTy c s mf
    (pa, a') <- emitSubstTy c s a
    (pb, b') <- emitSubstTy c s b
    cId <- emitNat c
    sId <- emitRepl s
    mfId <- emitTy mf
    aId <- emitTy a
    bId <- emitTy b
    mf'Id <- emitTy mf'
    a'Id <- emitTy a'
    b'Id <- emitTy b'
    nid <- emitMeta MSubstTyArr [cId, sId, mfId, aId, bId, mf'Id, a'Id, b'Id, pmf, pa, pb]
    pure (nid, TArr ModeP mf' TMultMany a' b')
emitSubstTy c s (TAll ModeP mf k b) = do
    (psr, s') <- emitShiftRepl Zero s
    (pmf, mf') <- emitSubstTy c s mf
    (pk, k') <- emitSubstKind c s k
    (pb, b') <- emitSubstTy (Succ c) s' b
    cId <- emitNat c
    sId <- emitRepl s
    s'Id <- emitRepl s'
    mfId <- emitTy mf
    kId <- emitKind k
    bId <- emitTy b
    mf'Id <- emitTy mf'
    k'Id <- emitKind k'
    b'Id <- emitTy b'
    nid <- emitMeta MSubstTyAll [cId, sId, s'Id, mfId, kId, bId, mf'Id, k'Id, b'Id, psr, pmf, pk, pb]
    pure (nid, TAll ModeP mf' k' b')
emitSubstTy c s (TPi ModeP vis TMultMany a b) = do
    (psr, s') <- emitShiftRepl Zero s
    (pa, a') <- emitSubstTy c s a
    (pb, b') <- emitSubstTy (Succ c) s' b
    cId <- emitNat c
    sId <- emitRepl s
    s'Id <- emitRepl s'
    visId <- emitRetVis vis
    aId <- emitTy a
    bId <- emitTy b
    a'Id <- emitTy a'
    b'Id <- emitTy b'
    nid <- emitMeta MSubstTyPi [cId, sId, s'Id, visId, aId, bId, a'Id, b'Id, psr, pa, pb]
    pure (nid, TPi ModeP vis TMultMany a' b')
emitSubstTy c s (TCoArr t1 t2 b) = do
    (psr, s') <- emitShiftRepl Zero s
    (p1, t1') <- emitSubstTy c s t1
    (p2, t2') <- emitSubstTy c s t2
    (pb, b') <- emitSubstTy (Succ c) s' b
    cId <- emitNat c
    sId <- emitRepl s
    s'Id <- emitRepl s'
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    t1'Id <- emitTy t1'
    t2'Id <- emitTy t2'
    b'Id <- emitTy b'
    nid <- emitMeta MSubstTyCoArr [cId, sId, s'Id, t1Id, t2Id, bId, t1'Id, t2'Id, b'Id, psr, p1, p2, pb]
    pure (nid, TCoArr t1' t2' b')
emitSubstTy c s (TCoArrR t1 t2 b) = do
    (psr, s') <- emitShiftRepl Zero s
    (p1, t1') <- emitSubstTy c s t1
    (p2, t2') <- emitSubstTy c s t2
    (pb, b') <- emitSubstTy (Succ c) s' b
    cId <- emitNat c
    sId <- emitRepl s
    s'Id <- emitRepl s'
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    t1'Id <- emitTy t1'
    t2'Id <- emitTy t2'
    b'Id <- emitTy b'
    nid <- emitMeta MSubstTyCoArrR [cId, sId, s'Id, t1Id, t2Id, bId, t1'Id, t2'Id, b'Id, psr, p1, p2, pb]
    pure (nid, TCoArrR t1' t2' b')
emitSubstTy c s (TCon d) = do
    cId <- emitNat c
    sId <- emitRepl s
    dId <- emitNat d
    nid <- emitMeta MSubstTyCon [cId, sId, dId]
    pure (nid, TCon d)
emitSubstTy c s (TApp f a) = do
    (pf, f') <- emitSubstTy c s f
    (pa, a') <- emitSubstTy c s a
    cId <- emitNat c
    sId <- emitRepl s
    fId <- emitTy f
    aId <- emitTy a
    f'Id <- emitTy f'
    a'Id <- emitTy a'
    nid <- emitMeta MSubstTyApp [cId, sId, fId, aId, f'Id, a'Id, pf, pa]
    pure (nid, TApp f' a')
emitSubstTy c s (TPro d i ts fs) = do
    (pts, ts') <- emitSubstTys c s ts
    (pfs, fs') <- emitSubstTys c s fs
    cId <- emitNat c
    sId <- emitRepl s
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    fsId <- emitTys fs
    ts'Id <- emitTys ts'
    fs'Id <- emitTys fs'
    nid <- emitMeta MSubstTyPro [cId, sId, dId, iId, tsId, fsId, ts'Id, fs'Id, pts, pfs]
    pure (nid, TPro d i ts' fs')
emitSubstTy c s (TTm e) = do
    (pe, e') <- emitSubstE c s e
    cId <- emitNat c
    sId <- emitRepl s
    eId <- emitExpr e
    e'Id <- emitExpr e'
    nid <- emitMeta MSubstTyTm [cId, sId, eId, e'Id, pe]
    pure (nid, TTm e')
emitSubstTy _ _ other = failDag ("unsupported Ty in substTy: " ++ take 48 (show other))

emitSubstTys :: Nat -> Repl -> [Ty] -> DagM (NodeId, [Ty])
emitSubstTys c s [] = do
    cId <- emitNat c
    sId <- emitRepl s
    nid <- emitMeta MSubstTysNil [cId, sId]
    pure (nid, [])
emitSubstTys c s (t : ts) = do
    (pt, t') <- emitSubstTy c s t
    (pts, ts') <- emitSubstTys c s ts
    cId <- emitNat c
    sId <- emitRepl s
    tId <- emitTy t
    tsId <- emitTys ts
    t'Id <- emitTy t'
    ts'Id <- emitTys ts'
    nid <- emitMeta MSubstTysCons [cId, sId, tId, tsId, t'Id, ts'Id, pt, pts]
    pure (nid, t' : ts')

emitSubstEVar :: Repl -> Maybe Nat -> DagM (NodeId, Expr)
emitSubstEVar s (Just y) = do
    sId <- emitRepl s
    yId <- emitNat y
    nid <- emitMeta MSubstEVarJust [sId, yId]
    pure (nid, EVar y)
emitSubstEVar (Repl t r e) Nothing = do
    tId <- emitTy t
    rId <- emitRArg r
    eId <- emitExpr e
    nid <- emitMeta MSubstEVarNothing [tId, rId, eId]
    pure (nid, e)

emitSubstE :: Nat -> Repl -> Expr -> DagM (NodeId, Expr)
emitSubstE c s (EMatch m) = do
    cId <- emitNat c
    sId <- emitRepl s
    mId <- emitMatchFlag m
    nid <- emitMeta MSubstEMatch [cId, sId, mId]
    pure (nid, EMatch m)
emitSubstE c s (EVar x) = do
    (pth, mn) <- emitThick c x
    (psv, res) <- emitSubstEVar s mn
    cId <- emitNat c
    sId <- emitRepl s
    xId <- emitNat x
    mnId <- emitMayNat mn
    resId <- emitExpr res
    nid <- emitMeta MSubstEVar [cId, sId, xId, mnId, resId, pth, psv]
    pure (nid, res)
emitSubstE c s (EApp f a) = do
    (pf, f') <- emitSubstE c s f
    (pa, a') <- emitSubstE c s a
    cId <- emitNat c
    sId <- emitRepl s
    fId <- emitExpr f
    aId <- emitExpr a
    f'Id <- emitExpr f'
    a'Id <- emitExpr a'
    nid <- emitMeta MSubstEApp [cId, sId, fId, aId, f'Id, a'Id, pf, pa]
    pure (nid, EApp f' a')
emitSubstE c s (ETApp e t) = do
    (pe, e') <- emitSubstE c s e
    (pt, t') <- emitSubstTy c s t
    cId <- emitNat c
    sId <- emitRepl s
    eId <- emitExpr e
    tId <- emitTy t
    e'Id <- emitExpr e'
    t'Id <- emitTy t'
    nid <- emitMeta MSubstETApp [cId, sId, eId, tId, e'Id, t'Id, pe, pt]
    pure (nid, ETApp e' t')
emitSubstE c s (ECon d i ts ord xs kos es) = do
    (pts, ts') <- emitSubstTys c s ts
    (pxs, xs') <- emitSubstTys c s xs
    (pkos, kos') <- emitSubstRArgs c s kos
    (pes, es') <- emitSubstEs c s es
    cId <- emitNat c
    sId <- emitRepl s
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    ordId <- emitSlotTags ord
    xsId <- emitTys xs
    kosId <- emitRArgs kos
    esId <- emitExprs es
    ts'Id <- emitTys ts'
    xs'Id <- emitTys xs'
    kos'Id <- emitRArgs kos'
    es'Id <- emitExprs es'
    nid <- emitMeta MSubstECon [cId, sId, dId, iId, tsId, ordId, xsId, kosId, esId, ts'Id, xs'Id, kos'Id, es'Id, pts, pxs, pkos, pes]
    pure (nid, ECon d i ts' ord xs' kos' es')
emitSubstE c s (ETy t) = do
    (pt, t') <- emitSubstTy c s t
    cId <- emitNat c
    sId <- emitRepl s
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MSubstETy [cId, sId, tId, t'Id, pt]
    pure (nid, ETy t')
emitSubstE _ _ other = failDag ("unsupported Expr in type-level substE: " ++ take 48 (show other))

emitSubstEs :: Nat -> Repl -> [Expr] -> DagM (NodeId, [Expr])
emitSubstEs c s [] = do
    cId <- emitNat c
    sId <- emitRepl s
    nid <- emitMeta MSubstEsNil [cId, sId]
    pure (nid, [])
emitSubstEs c s (e : es) = do
    (p1, e') <- emitSubstE c s e
    (p2, es') <- emitSubstEs c s es
    cId <- emitNat c
    sId <- emitRepl s
    eId <- emitExpr e
    esId <- emitExprs es
    e'Id <- emitExpr e'
    es'Id <- emitExprs es'
    nid <- emitMeta MSubstEsCons [cId, sId, eId, esId, e'Id, es'Id, p1, p2]
    pure (nid, e' : es')

emitSubstCoVar :: Repl -> Maybe Nat -> DagM (NodeId, Co)
emitSubstCoVar s (Just y) = do
    sId <- emitRepl s
    yId <- emitNat y
    nid <- emitMeta MSubstCoVarJust [sId, yId]
    pure (nid, CoVar y)
emitSubstCoVar (Repl t (RANom co) e) Nothing = do
    tId <- emitTy t
    coId <- emitCo co
    eId <- emitExpr e
    nid <- emitMeta MSubstCoVarNom [tId, coId, eId]
    pure (nid, co)
emitSubstCoVar (Repl t (RARep rco) e) Nothing = do
    tId <- emitTy t
    rcoId <- emitRCo rco
    eId <- emitExpr e
    nid <- emitMeta MSubstCoVarRep [tId, rcoId, eId]
    pure (nid, CoRefl unitBody)
emitSubstCoVar (Repl t (RAPhant a b) e) Nothing = do
    tId <- emitTy t
    aId <- emitTy a
    bId <- emitTy b
    eId <- emitExpr e
    nid <- emitMeta MSubstCoVarPhant [tId, aId, bId, eId]
    pure (nid, CoRefl unitBody)
emitSubstCoVar (Repl _ (RASizeOrd _) _) Nothing = failDag "unsupported substCoVar RASizeOrd in LF fragment"
emitSubstCoVar (Repl _ (RASizeSub _) _) Nothing = failDag "unsupported substCoVar RASizeSub in LF fragment"

emitSubstCo :: Nat -> Repl -> Co -> DagM (NodeId, Co)
emitSubstCo c s (CoVar x) = do
    (pth, mn) <- emitThick c x
    (psv, res) <- emitSubstCoVar s mn
    cId <- emitNat c
    sId <- emitRepl s
    xId <- emitNat x
    mnId <- emitMayNat mn
    resId <- emitCo res
    nid <- emitMeta MSubstCoVar [cId, sId, xId, mnId, resId, pth, psv]
    pure (nid, res)
emitSubstCo c s (CoRefl t) = do
    (pt, t') <- emitSubstTy c s t
    cId <- emitNat c
    sId <- emitRepl s
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MSubstCoRefl [cId, sId, tId, t'Id, pt]
    pure (nid, CoRefl t')
emitSubstCo c s (CoSym co) = do
    (pc, co') <- emitSubstCo c s co
    cId <- emitNat c
    sId <- emitRepl s
    coId <- emitCo co
    co'Id <- emitCo co'
    nid <- emitMeta MSubstCoSym [cId, sId, coId, co'Id, pc]
    pure (nid, CoSym co')
emitSubstCo c s (CoTrans c1 c2) = do
    (p1, c1') <- emitSubstCo c s c1
    (p2, c2') <- emitSubstCo c s c2
    cId <- emitNat c
    sId <- emitRepl s
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    c1'Id <- emitCo c1'
    c2'Id <- emitCo c2'
    nid <- emitMeta MSubstCoTrans [cId, sId, c1Id, c2Id, c1'Id, c2'Id, p1, p2]
    pure (nid, CoTrans c1' c2')
emitSubstCo c s (CoCon d cs) = do
    (pcs, cs') <- emitSubstCos c s cs
    cId <- emitNat c
    sId <- emitRepl s
    dId <- emitNat d
    csId <- emitCos cs
    cs'Id <- emitCos cs'
    nid <- emitMeta MSubstCoCon [cId, sId, dId, csId, cs'Id, pcs]
    pure (nid, CoCon d cs')
emitSubstCo c s (CoApp c1 c2) = do
    (p1, c1') <- emitSubstCo c s c1
    (p2, c2') <- emitSubstCo c s c2
    cId <- emitNat c
    sId <- emitRepl s
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    c1'Id <- emitCo c1'
    c2'Id <- emitCo c2'
    nid <- emitMeta MSubstCoApp [cId, sId, c1Id, c2Id, c1'Id, c2'Id, p1, p2]
    pure (nid, CoApp c1' c2')
emitSubstCo c s (CoPro d i ts cs) = do
    (pts, ts') <- emitSubstTys c s ts
    (pcs, cs') <- emitSubstCos c s cs
    cId <- emitNat c
    sId <- emitRepl s
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    csId <- emitCos cs
    ts'Id <- emitTys ts'
    cs'Id <- emitCos cs'
    nid <- emitMeta MSubstCoPro [cId, sId, dId, iId, tsId, csId, ts'Id, cs'Id, pts, pcs]
    pure (nid, CoPro d i ts' cs')
emitSubstCo c s (CoNth k co) = do
    (pc, co') <- emitSubstCo c s co
    cId <- emitNat c
    sId <- emitRepl s
    kId <- emitNat k
    coId <- emitCo co
    co'Id <- emitCo co'
    nid <- emitMeta MSubstCoNth [cId, sId, kId, coId, co'Id, pc]
    pure (nid, CoNth k co')
emitSubstCo c s (CoArr ModeP mf (CoRefl TMultMany) c1 c2) = do
    (pmf, mf') <- emitSubstTy c s mf
    (p1, c1') <- emitSubstCo c s c1
    (p2, c2') <- emitSubstCo c s c2
    cId <- emitNat c
    sId <- emitRepl s
    mfId <- emitTy mf
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    mf'Id <- emitTy mf'
    c1'Id <- emitCo c1'
    c2'Id <- emitCo c2'
    nid <- emitMeta MSubstCoArr [cId, sId, mfId, c1Id, c2Id, mf'Id, c1'Id, c2'Id, pmf, p1, p2]
    pure (nid, CoArr ModeP mf' (CoRefl TMultMany) c1' c2')
emitSubstCo c s (CoAll ModeP mf k co) = do
    (psr, s') <- emitShiftRepl Zero s
    (pmf, mf') <- emitSubstTy c s mf
    (pk, k') <- emitSubstKind c s k
    (pc, co') <- emitSubstCo (Succ c) s' co
    cId <- emitNat c
    sId <- emitRepl s
    s'Id <- emitRepl s'
    mfId <- emitTy mf
    kId <- emitKind k
    coId <- emitCo co
    mf'Id <- emitTy mf'
    k'Id <- emitKind k'
    co'Id <- emitCo co'
    nid <- emitMeta MSubstCoAll [cId, sId, s'Id, mfId, kId, coId, mf'Id, k'Id, co'Id, psr, pmf, pk, pc]
    pure (nid, CoAll ModeP mf' k' co')
emitSubstCo _ _ other = failDag ("unsupported Co in substCo: " ++ take 48 (show other))

emitSubstCos :: Nat -> Repl -> [Co] -> DagM (NodeId, [Co])
emitSubstCos c s [] = do
    cId <- emitNat c
    sId <- emitRepl s
    nid <- emitMeta MSubstCosNil [cId, sId]
    pure (nid, [])
emitSubstCos c s (co : cos) = do
    (p1, co') <- emitSubstCo c s co
    (p2, cos') <- emitSubstCos c s cos
    cId <- emitNat c
    sId <- emitRepl s
    coId <- emitCo co
    cosId <- emitCos cos
    co'Id <- emitCo co'
    cos'Id <- emitCos cos'
    nid <- emitMeta MSubstCosCons [cId, sId, coId, cosId, co'Id, cos'Id, p1, p2]
    pure (nid, co' : cos')

emitSubstRCoVar :: Repl -> Maybe Nat -> DagM (NodeId, RCo)
emitSubstRCoVar s (Just y) = do
    sId <- emitRepl s
    yId <- emitNat y
    nid <- emitMeta MSubstRCoVarJust [sId, yId]
    pure (nid, RCoVar y)
emitSubstRCoVar (Repl t (RANom co) e) Nothing = do
    tId <- emitTy t
    coId <- emitCo co
    eId <- emitExpr e
    nid <- emitMeta MSubstRCoVarNom [tId, coId, eId]
    pure (nid, RCoRefl unitBody)
emitSubstRCoVar (Repl t (RARep rco) e) Nothing = do
    tId <- emitTy t
    rcoId <- emitRCo rco
    eId <- emitExpr e
    nid <- emitMeta MSubstRCoVarRep [tId, rcoId, eId]
    pure (nid, rco)
emitSubstRCoVar (Repl t (RAPhant a b) e) Nothing = do
    tId <- emitTy t
    aId <- emitTy a
    bId <- emitTy b
    eId <- emitExpr e
    nid <- emitMeta MSubstRCoVarPhant [tId, aId, bId, eId]
    pure (nid, RCoRefl unitBody)
emitSubstRCoVar (Repl _ (RASizeOrd _) _) Nothing = failDag "unsupported substRCoVar RASizeOrd in LF fragment"
emitSubstRCoVar (Repl _ (RASizeSub _) _) Nothing = failDag "unsupported substRCoVar RASizeSub in LF fragment"

emitSubstRCo :: Nat -> Repl -> RCo -> DagM (NodeId, RCo)
emitSubstRCo c s (RCoVar x) = do
    (pth, mn) <- emitThick c x
    (psv, res) <- emitSubstRCoVar s mn
    cId <- emitNat c
    sId <- emitRepl s
    xId <- emitNat x
    mnId <- emitMayNat mn
    resId <- emitRCo res
    nid <- emitMeta MSubstRCoVar [cId, sId, xId, mnId, resId, pth, psv]
    pure (nid, res)
emitSubstRCo c s (RCoRefl t) = do
    (pt, t') <- emitSubstTy c s t
    cId <- emitNat c
    sId <- emitRepl s
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MSubstRCoRefl [cId, sId, tId, t'Id, pt]
    pure (nid, RCoRefl t')
emitSubstRCo c s (RCoSym r) = do
    (pr, r') <- emitSubstRCo c s r
    cId <- emitNat c
    sId <- emitRepl s
    rId <- emitRCo r
    r'Id <- emitRCo r'
    nid <- emitMeta MSubstRCoSym [cId, sId, rId, r'Id, pr]
    pure (nid, RCoSym r')
emitSubstRCo c s (RCoTrans r1 r2) = do
    (p1, r1') <- emitSubstRCo c s r1
    (p2, r2') <- emitSubstRCo c s r2
    cId <- emitNat c
    sId <- emitRepl s
    r1Id <- emitRCo r1
    r2Id <- emitRCo r2
    r1'Id <- emitRCo r1'
    r2'Id <- emitRCo r2'
    nid <- emitMeta MSubstRCoTrans [cId, sId, r1Id, r2Id, r1'Id, r2'Id, p1, p2]
    pure (nid, RCoTrans r1' r2')
emitSubstRCo c s (RCoSub co) = do
    (pc, co') <- emitSubstCo c s co
    cId <- emitNat c
    sId <- emitRepl s
    coId <- emitCo co
    co'Id <- emitCo co'
    nid <- emitMeta MSubstRCoSub [cId, sId, coId, co'Id, pc]
    pure (nid, RCoSub co')
emitSubstRCo c s (RCoNew d ts) = do
    (pts, ts') <- emitSubstTys c s ts
    cId <- emitNat c
    sId <- emitRepl s
    dId <- emitNat d
    tsId <- emitTys ts
    ts'Id <- emitTys ts'
    nid <- emitMeta MSubstRCoNew [cId, sId, dId, tsId, ts'Id, pts]
    pure (nid, RCoNew d ts')
emitSubstRCo c s (RCoArr ModeP mf (CoRefl TMultMany) r1 r2) = do
    (pmf, mf') <- emitSubstTy c s mf
    (p1, r1') <- emitSubstRCo c s r1
    (p2, r2') <- emitSubstRCo c s r2
    cId <- emitNat c
    sId <- emitRepl s
    mfId <- emitTy mf
    r1Id <- emitRCo r1
    r2Id <- emitRCo r2
    mf'Id <- emitTy mf'
    r1'Id <- emitRCo r1'
    r2'Id <- emitRCo r2'
    nid <- emitMeta MSubstRCoArr [cId, sId, mfId, r1Id, r2Id, mf'Id, r1'Id, r2'Id, pmf, p1, p2]
    pure (nid, RCoArr ModeP mf' (CoRefl TMultMany) r1' r2')
emitSubstRCo c s (RCoAll ModeP mf k r) = do
    (psr, s') <- emitShiftRepl Zero s
    (pmf, mf') <- emitSubstTy c s mf
    (pk, k') <- emitSubstKind c s k
    (pr, r') <- emitSubstRCo (Succ c) s' r
    cId <- emitNat c
    sId <- emitRepl s
    s'Id <- emitRepl s'
    mfId <- emitTy mf
    kId <- emitKind k
    rId <- emitRCo r
    mf'Id <- emitTy mf'
    k'Id <- emitKind k'
    r'Id <- emitRCo r'
    nid <- emitMeta MSubstRCoAll [cId, sId, s'Id, mfId, kId, rId, mf'Id, k'Id, r'Id, psr, pmf, pk, pr]
    pure (nid, RCoAll ModeP mf' k' r')
emitSubstRCo _ _ other = failDag ("unsupported RCo in substRCo: " ++ take 48 (show other))

emitSubstRArg :: Nat -> Repl -> RArg -> DagM (NodeId, RArg)
emitSubstRArg c s (RANom co) = do
    (pc, co') <- emitSubstCo c s co
    cId <- emitNat c
    sId <- emitRepl s
    coId <- emitCo co
    co'Id <- emitCo co'
    nid <- emitMeta MSubstRArgNom [cId, sId, coId, co'Id, pc]
    pure (nid, RANom co')
emitSubstRArg c s (RARep r) = do
    (pr, r') <- emitSubstRCo c s r
    cId <- emitNat c
    sId <- emitRepl s
    rId <- emitRCo r
    r'Id <- emitRCo r'
    nid <- emitMeta MSubstRArgRep [cId, sId, rId, r'Id, pr]
    pure (nid, RARep r')
emitSubstRArg c s (RAPhant t1 t2) = do
    (p1, t1') <- emitSubstTy c s t1
    (p2, t2') <- emitSubstTy c s t2
    cId <- emitNat c
    sId <- emitRepl s
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    t1'Id <- emitTy t1'
    t2'Id <- emitTy t2'
    nid <- emitMeta MSubstRArgPhant [cId, sId, t1Id, t2Id, t1'Id, t2'Id, p1, p2]
    pure (nid, RAPhant t1' t2')
emitSubstRArg _ _ (RASizeOrd _) = failDag "unsupported substRArg RASizeOrd in LF fragment"
emitSubstRArg _ _ (RASizeSub _) = failDag "unsupported substRArg RASizeSub in LF fragment"

emitSubstRArgs :: Nat -> Repl -> [RArg] -> DagM (NodeId, [RArg])
emitSubstRArgs c s [] = do
    cId <- emitNat c
    sId <- emitRepl s
    nid <- emitMeta MSubstRArgsNil [cId, sId]
    pure (nid, [])
emitSubstRArgs c s (r : rs) = do
    (p1, r') <- emitSubstRArg c s r
    (p2, rs') <- emitSubstRArgs c s rs
    cId <- emitNat c
    sId <- emitRepl s
    rId <- emitRArg r
    rsId <- emitRArgs rs
    r'Id <- emitRArg r'
    rs'Id <- emitRArgs rs'
    nid <- emitMeta MSubstRArgsCons [cId, sId, rId, rsId, r'Id, rs'Id, p1, p2]
    pure (nid, r' : rs')

emitArgAt :: [Arg] -> Nat -> DagM (NodeId, Arg)
emitArgAt [] x = do
    xId <- emitNat x
    nid <- emitMeta MArgAtNil [xId]
    pure (nid, ArgTy unitBody)
emitArgAt (a : as) Zero = do
    aId <- emitArg a
    asId <- emitArgs as
    nid <- emitMeta MArgAtZero [aId, asId]
    pure (nid, a)
emitArgAt (a : as) (Succ x) = do
    (pId, res) <- emitArgAt as x
    aId <- emitArg a
    asId <- emitArgs as
    xId <- emitNat x
    resId <- emitArg res
    nid <- emitMeta MArgAtSucc [aId, asId, xId, resId, pId]
    pure (nid, res)

emitArgTy :: Arg -> DagM (NodeId, Ty)
emitArgTy (ArgTy t) = do
    tId <- emitTy t
    nid <- emitMeta MArgTyTy [tId]
    pure (nid, t)
emitArgTy (ArgCo co) = do
    coId <- emitCo co
    nid <- emitMeta MArgTyCo [coId]
    pure (nid, unitBody)

emitSubstParamsKindD :: Nat -> [Arg] -> Kind -> DagM (NodeId, Kind)
emitSubstParamsKindD d env KType = do
    dId <- emitNat d
    envId <- emitArgs env
    nid <- emitMeta MSubstParamsKindType [dId, envId]
    pure (nid, KType)
emitSubstParamsKindD d env (KTy t) = do
    (pt, t') <- emitSubstParamsD d env t
    dId <- emitNat d
    envId <- emitArgs env
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MSubstParamsKindTy [dId, envId, tId, t'Id, pt]
    pure (nid, KTy t')
emitSubstParamsKindD d env (KFun m k1 k2) = do
    (pse, env') <- emitShiftArgs Zero env
    (pm, m') <- emitSubstParamsD d env m
    (pk1, k1') <- emitSubstParamsKindD d env k1
    (pk2, k2') <- emitSubstParamsKindD (Succ d) (ArgTy (TVar Zero) : env') k2
    dId <- emitNat d
    envId <- emitArgs env
    env'Id <- emitArgs env'
    mId <- emitTy m
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    m'Id <- emitTy m'
    k1'Id <- emitKind k1'
    k2'Id <- emitKind k2'
    nid <- emitMeta MSubstParamsKindFun [dId, envId, env'Id, mId, k1Id, k2Id, m'Id, k1'Id, k2'Id, pse, pm, pk1, pk2]
    pure (nid, KFun m' k1' k2')
emitSubstParamsKindD _ _ other = failDag ("unsupported Kind in substParamsKindD: " ++ take 48 (show other))

emitSubstParamsD :: Nat -> [Arg] -> Ty -> DagM (NodeId, Ty)
emitSubstParamsD d env TMatchability = do
    dId <- emitNat d
    envId <- emitArgs env
    nid <- emitMeta MSubstParamsMatchability [dId, envId]
    pure (nid, TMatchability)
emitSubstParamsD d env (TVar x) = do
    (pa, arg) <- emitArgAt env x
    (pat, res) <- emitArgTy arg
    dId <- emitNat d
    envId <- emitArgs env
    xId <- emitNat x
    argId <- emitArg arg
    resId <- emitTy res
    nid <- emitMeta MSubstParamsVar [dId, envId, xId, argId, resId, pa, pat]
    pure (nid, res)
emitSubstParamsD d env (TArr ModeP mf TMultMany a b) = do
    (pmf, mf') <- emitSubstParamsD d env mf
    (pa, a') <- emitSubstParamsD d env a
    (pb, b') <- emitSubstParamsD d env b
    dId <- emitNat d
    envId <- emitArgs env
    mfId <- emitTy mf
    aId <- emitTy a
    bId <- emitTy b
    mf'Id <- emitTy mf'
    a'Id <- emitTy a'
    b'Id <- emitTy b'
    nid <- emitMeta MSubstParamsArr [dId, envId, mfId, aId, bId, mf'Id, a'Id, b'Id, pmf, pa, pb]
    pure (nid, TArr ModeP mf' TMultMany a' b')
emitSubstParamsD d env (TAll ModeP mf k b) = do
    (pse, env') <- emitShiftArgs Zero env
    (pmf, mf') <- emitSubstParamsD d env mf
    (pk, k') <- emitSubstParamsKindD d env k
    (pb, b') <- emitSubstParamsD (Succ d) (ArgTy (TVar Zero) : env') b
    dId <- emitNat d
    envId <- emitArgs env
    env'Id <- emitArgs env'
    mfId <- emitTy mf
    kId <- emitKind k
    bId <- emitTy b
    mf'Id <- emitTy mf'
    k'Id <- emitKind k'
    b'Id <- emitTy b'
    nid <- emitMeta MSubstParamsAll [dId, envId, env'Id, mfId, kId, bId, mf'Id, k'Id, b'Id, pse, pmf, pk, pb]
    pure (nid, TAll ModeP mf' k' b')
emitSubstParamsD d env (TPi ModeP vis TMultMany a b) = do
    (pse, env') <- emitShiftArgs Zero env
    (pa, a') <- emitSubstParamsD d env a
    (pb, b') <- emitSubstParamsD (Succ d) (ArgTy (TVar Zero) : env') b
    dId <- emitNat d
    envId <- emitArgs env
    env'Id <- emitArgs env'
    visId <- emitRetVis vis
    aId <- emitTy a
    bId <- emitTy b
    a'Id <- emitTy a'
    b'Id <- emitTy b'
    nid <- emitMeta MSubstParamsPi [dId, envId, env'Id, visId, aId, bId, a'Id, b'Id, pse, pa, pb]
    pure (nid, TPi ModeP vis TMultMany a' b')
emitSubstParamsD d env (TCoArr t1 t2 b) = do
    (pse, env') <- emitShiftArgs Zero env
    (p1, t1') <- emitSubstParamsD d env t1
    (p2, t2') <- emitSubstParamsD d env t2
    (pb, b') <- emitSubstParamsD (Succ d) (ArgTy (TVar Zero) : env') b
    dId <- emitNat d
    envId <- emitArgs env
    env'Id <- emitArgs env'
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    t1'Id <- emitTy t1'
    t2'Id <- emitTy t2'
    b'Id <- emitTy b'
    nid <- emitMeta MSubstParamsCoArr [dId, envId, env'Id, t1Id, t2Id, bId, t1'Id, t2'Id, b'Id, pse, p1, p2, pb]
    pure (nid, TCoArr t1' t2' b')
emitSubstParamsD d env (TCoArrR t1 t2 b) = do
    (pse, env') <- emitShiftArgs Zero env
    (p1, t1') <- emitSubstParamsD d env t1
    (p2, t2') <- emitSubstParamsD d env t2
    (pb, b') <- emitSubstParamsD (Succ d) (ArgTy (TVar Zero) : env') b
    dId <- emitNat d
    envId <- emitArgs env
    env'Id <- emitArgs env'
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    t1'Id <- emitTy t1'
    t2'Id <- emitTy t2'
    b'Id <- emitTy b'
    nid <- emitMeta MSubstParamsCoArrR [dId, envId, env'Id, t1Id, t2Id, bId, t1'Id, t2'Id, b'Id, pse, p1, p2, pb]
    pure (nid, TCoArrR t1' t2' b')
emitSubstParamsD d env (TCon c) = do
    dId <- emitNat d
    envId <- emitArgs env
    cId <- emitNat c
    nid <- emitMeta MSubstParamsCon [dId, envId, cId]
    pure (nid, TCon c)
emitSubstParamsD d env (TApp f a) = do
    (pf, f') <- emitSubstParamsD d env f
    (pa, a') <- emitSubstParamsD d env a
    dId <- emitNat d
    envId <- emitArgs env
    fId <- emitTy f
    aId <- emitTy a
    f'Id <- emitTy f'
    a'Id <- emitTy a'
    nid <- emitMeta MSubstParamsApp [dId, envId, fId, aId, f'Id, a'Id, pf, pa]
    pure (nid, TApp f' a')
emitSubstParamsD d env (TPro c i ts fs) = do
    (pts, ts') <- emitSubstParamsListD d env ts
    (pfs, fs') <- emitSubstParamsListD d env fs
    dId <- emitNat d
    envId <- emitArgs env
    cId <- emitNat c
    iId <- emitNat i
    tsId <- emitTys ts
    fsId <- emitTys fs
    ts'Id <- emitTys ts'
    fs'Id <- emitTys fs'
    nid <- emitMeta MSubstParamsPro [dId, envId, cId, iId, tsId, fsId, ts'Id, fs'Id, pts, pfs]
    pure (nid, TPro c i ts' fs')
emitSubstParamsD d env (TTm e) = do
    (pe, e') <- emitSubstParamsED d env e
    dId <- emitNat d
    envId <- emitArgs env
    eId <- emitExpr e
    e'Id <- emitExpr e'
    nid <- emitMeta MSubstParamsTm [dId, envId, eId, e'Id, pe]
    pure (nid, TTm e')
emitSubstParamsD _ _ other = failDag ("unsupported Ty in substParamsD: " ++ take 48 (show other))

emitSubstParamsListD :: Nat -> [Arg] -> [Ty] -> DagM (NodeId, [Ty])
emitSubstParamsListD d env [] = do
    dId <- emitNat d
    envId <- emitArgs env
    nid <- emitMeta MSubstParamsListNil [dId, envId]
    pure (nid, [])
emitSubstParamsListD d env (t : ts) = do
    (pt, t') <- emitSubstParamsD d env t
    (pts, ts') <- emitSubstParamsListD d env ts
    dId <- emitNat d
    envId <- emitArgs env
    tId <- emitTy t
    tsId <- emitTys ts
    t'Id <- emitTy t'
    ts'Id <- emitTys ts'
    nid <- emitMeta MSubstParamsListCons [dId, envId, tId, tsId, t'Id, ts'Id, pt, pts]
    pure (nid, t' : ts')

emitSubstParamsED :: Nat -> [Arg] -> Expr -> DagM (NodeId, Expr)
emitSubstParamsED d env (EMatch m) = do
    dId <- emitNat d
    envId <- emitArgs env
    mId <- emitMatchFlag m
    nid <- emitMeta MSubstParamsEMatch [dId, envId, mId]
    pure (nid, EMatch m)
emitSubstParamsED d env (EVar x) = do
    (pa, arg) <- emitArgAt env x
    (pat, t) <- emitArgTy arg
    (pu, res) <- emitUnreflect t
    dId <- emitNat d
    envId <- emitArgs env
    xId <- emitNat x
    argId <- emitArg arg
    tId <- emitTy t
    resId <- emitExpr res
    nid <- emitMeta MSubstParamsEVar [dId, envId, xId, argId, tId, resId, pa, pat, pu]
    pure (nid, res)
emitSubstParamsED d env (EApp f a) = do
    (pf, f') <- emitSubstParamsED d env f
    (pa, a') <- emitSubstParamsED d env a
    dId <- emitNat d
    envId <- emitArgs env
    fId <- emitExpr f
    aId <- emitExpr a
    f'Id <- emitExpr f'
    a'Id <- emitExpr a'
    nid <- emitMeta MSubstParamsEApp [dId, envId, fId, aId, f'Id, a'Id, pf, pa]
    pure (nid, EApp f' a')
emitSubstParamsED d env (ETApp e t) = do
    (pe, e') <- emitSubstParamsED d env e
    (pt, t') <- emitSubstParamsD d env t
    dId <- emitNat d
    envId <- emitArgs env
    eId <- emitExpr e
    tId <- emitTy t
    e'Id <- emitExpr e'
    t'Id <- emitTy t'
    nid <- emitMeta MSubstParamsETApp [dId, envId, eId, tId, e'Id, t'Id, pe, pt]
    pure (nid, ETApp e' t')
emitSubstParamsED d env (ECon c i ts ord xs [] es) = do
    (pts, ts') <- emitSubstParamsListD d env ts
    (pxs, xs') <- emitSubstParamsListD d env xs
    (pes, es') <- emitSubstParamsEsD d env es
    dId <- emitNat d
    envId <- emitArgs env
    cId <- emitNat c
    iId <- emitNat i
    tsId <- emitTys ts
    ordId <- emitSlotTags ord
    xsId <- emitTys xs
    esId <- emitExprs es
    ts'Id <- emitTys ts'
    xs'Id <- emitTys xs'
    es'Id <- emitExprs es'
    nid <- emitMeta MSubstParamsEConNil [dId, envId, cId, iId, tsId, ordId, xsId, esId, ts'Id, xs'Id, es'Id, pts, pxs, pes]
    pure (nid, ECon c i ts' ord xs' [] es')
emitSubstParamsED d env (ETy t) = do
    (pt, t') <- emitSubstParamsD d env t
    dId <- emitNat d
    envId <- emitArgs env
    tId <- emitTy t
    t'Id <- emitTy t'
    nid <- emitMeta MSubstParamsETy [dId, envId, tId, t'Id, pt]
    pure (nid, ETy t')
emitSubstParamsED _ _ other = failDag ("unsupported Expr in substParamsED: " ++ take 48 (show other))

emitSubstParamsEsD :: Nat -> [Arg] -> [Expr] -> DagM (NodeId, [Expr])
emitSubstParamsEsD d env [] = do
    dId <- emitNat d
    envId <- emitArgs env
    nid <- emitMeta MSubstParamsEsNil [dId, envId]
    pure (nid, [])
emitSubstParamsEsD d env (e : es) = do
    (p1, e') <- emitSubstParamsED d env e
    (p2, es') <- emitSubstParamsEsD d env es
    dId <- emitNat d
    envId <- emitArgs env
    eId <- emitExpr e
    esId <- emitExprs es
    e'Id <- emitExpr e'
    es'Id <- emitExprs es'
    nid <- emitMeta MSubstParamsEsCons [dId, envId, eId, esId, e'Id, es'Id, p1, p2]
    pure (nid, e' : es')

emitFreshIndex :: Nat -> Nat -> DagM (NodeId, Bool)
emitFreshIndex Zero Zero = do
    nid <- emitMeta MFreshIndexZZ []
    pure (nid, False)
emitFreshIndex Zero (Succ x) = do
    xId <- emitNat x
    nid <- emitMeta MFreshIndexZS [xId]
    pure (nid, True)
emitFreshIndex (Succ c) Zero = do
    cId <- emitNat c
    nid <- emitMeta MFreshIndexSZ [cId]
    pure (nid, True)
emitFreshIndex (Succ c) (Succ x) = do
    (pId, b) <- emitFreshIndex c x
    cId <- emitNat c
    xId <- emitNat x
    bId <- emitBool b
    nid <- emitMeta MFreshIndexSS [cId, xId, bId, pId]
    pure (nid, b)

emitFreshBoth :: Bool -> Bool -> DagM (NodeId, Bool)
emitFreshBoth False b = do
    bId <- emitBool b
    nid <- emitMeta MFreshBothFalse [bId]
    pure (nid, False)
emitFreshBoth True b = do
    bId <- emitBool b
    nid <- emitMeta MFreshBothTrue [bId]
    pure (nid, b)

emitFreshFlagK :: Nat -> Kind -> DagM (NodeId, Bool)
emitFreshFlagK c KType = do
    cId <- emitNat c
    nid <- emitMeta MFreshFlagKType [cId]
    pure (nid, True)
emitFreshFlagK c (KTy t) = do
    (pt, b) <- emitFreshFlagTy c t
    cId <- emitNat c
    tId <- emitTy t
    bId <- emitBool b
    nid <- emitMeta MFreshFlagKTy [cId, tId, bId, pt]
    pure (nid, b)
emitFreshFlagK c (KFun m k1 k2) = do
    (pm, bm) <- emitFreshFlagTy c m
    (pk1, b1) <- emitFreshFlagK c k1
    (pk2, b2) <- emitFreshFlagK (Succ c) k2
    (p12, b12) <- emitFreshBoth b1 b2
    (pall, ball) <- emitFreshBoth bm b12
    cId <- emitNat c
    mId <- emitTy m
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    bmId <- emitBool bm
    b1Id <- emitBool b1
    b2Id <- emitBool b2
    b12Id <- emitBool b12
    ballId <- emitBool ball
    nid <- emitMeta MFreshFlagKFun [cId, mId, k1Id, k2Id, bmId, b1Id, b2Id, b12Id, ballId, pm, pk1, pk2, p12, pall]
    pure (nid, ball)
emitFreshFlagK _ other = failDag ("unsupported Kind in freshFlagK: " ++ take 48 (show other))

emitFreshFlagTy :: Nat -> Ty -> DagM (NodeId, Bool)
emitFreshFlagTy c (TVar x) = do
    (px, b) <- emitFreshIndex c x
    cId <- emitNat c
    xId <- emitNat x
    bId <- emitBool b
    nid <- emitMeta MFreshFlagTyVar [cId, xId, bId, px]
    pure (nid, b)
emitFreshFlagTy c TMatchability = do
    cId <- emitNat c
    nid <- emitMeta MFreshFlagTyMatchability [cId]
    pure (nid, True)
emitFreshFlagTy c (TArr ModeP mf TMultMany a b) = do
    (pmf, bmf) <- emitFreshFlagTy c mf
    (pa, ba) <- emitFreshFlagTy c a
    (pb, bb) <- emitFreshFlagTy c b
    (pab, bab) <- emitFreshBoth ba bb
    (pall, ball) <- emitFreshBoth bmf bab
    cId <- emitNat c
    mfId <- emitTy mf
    aId <- emitTy a
    bId <- emitTy b
    bmfId <- emitBool bmf
    baId <- emitBool ba
    bbId <- emitBool bb
    babId <- emitBool bab
    ballId <- emitBool ball
    nid <- emitMeta MFreshFlagTyArr [cId, mfId, aId, bId, bmfId, baId, bbId, babId, ballId, pmf, pa, pb, pab, pall]
    pure (nid, ball)
emitFreshFlagTy c (TAll ModeP mf k b) = do
    (pmf, bmf) <- emitFreshFlagTy c mf
    (pk, bk) <- emitFreshFlagK c k
    (pb, bb) <- emitFreshFlagTy (Succ c) b
    (pkb, bkb) <- emitFreshBoth bk bb
    (pall, ball) <- emitFreshBoth bmf bkb
    cId <- emitNat c
    mfId <- emitTy mf
    kId <- emitKind k
    bId <- emitTy b
    bmfId <- emitBool bmf
    bkId <- emitBool bk
    bbId <- emitBool bb
    bkbId <- emitBool bkb
    ballId <- emitBool ball
    nid <- emitMeta MFreshFlagTyAll [cId, mfId, kId, bId, bmfId, bkId, bbId, bkbId, ballId, pmf, pk, pb, pkb, pall]
    pure (nid, ball)
emitFreshFlagTy c (TPi ModeP vis TMultMany a b) = do
    (pa, ba) <- emitFreshFlagTy c a
    (pb, bb) <- emitFreshFlagTy (Succ c) b
    (pab, bab) <- emitFreshBoth ba bb
    cId <- emitNat c
    visId <- emitRetVis vis
    aId <- emitTy a
    bId <- emitTy b
    baId <- emitBool ba
    bbId <- emitBool bb
    babId <- emitBool bab
    nid <- emitMeta MFreshFlagTyPi [cId, visId, aId, bId, baId, bbId, babId, pa, pb, pab]
    pure (nid, bab)
emitFreshFlagTy c (TCoArr t1 t2 b) = do
    (p1, b1) <- emitFreshFlagTy c t1
    (p2, b2) <- emitFreshFlagTy c t2
    (pb, bb) <- emitFreshFlagTy (Succ c) b
    (p2b, b2b) <- emitFreshBoth b2 bb
    (pall, ball) <- emitFreshBoth b1 b2b
    cId <- emitNat c
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    b1Id <- emitBool b1
    b2Id <- emitBool b2
    bbId <- emitBool bb
    b2bId <- emitBool b2b
    ballId <- emitBool ball
    nid <- emitMeta MFreshFlagTyCoArr [cId, t1Id, t2Id, bId, b1Id, b2Id, bbId, b2bId, ballId, p1, p2, pb, p2b, pall]
    pure (nid, ball)
emitFreshFlagTy c (TCoArrR t1 t2 b) = do
    (p1, b1) <- emitFreshFlagTy c t1
    (p2, b2) <- emitFreshFlagTy c t2
    (pb, bb) <- emitFreshFlagTy (Succ c) b
    (p2b, b2b) <- emitFreshBoth b2 bb
    (pall, ball) <- emitFreshBoth b1 b2b
    cId <- emitNat c
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    b1Id <- emitBool b1
    b2Id <- emitBool b2
    bbId <- emitBool bb
    b2bId <- emitBool b2b
    ballId <- emitBool ball
    nid <- emitMeta MFreshFlagTyCoArrR [cId, t1Id, t2Id, bId, b1Id, b2Id, bbId, b2bId, ballId, p1, p2, pb, p2b, pall]
    pure (nid, ball)
emitFreshFlagTy c (TCon d) = do
    cId <- emitNat c
    dId <- emitNat d
    nid <- emitMeta MFreshFlagTyCon [cId, dId]
    pure (nid, True)
emitFreshFlagTy c (TApp f a) = do
    (pf, bf) <- emitFreshFlagTy c f
    (pa, ba) <- emitFreshFlagTy c a
    (pfa, bfa) <- emitFreshBoth bf ba
    cId <- emitNat c
    fId <- emitTy f
    aId <- emitTy a
    bfId <- emitBool bf
    baId <- emitBool ba
    bfaId <- emitBool bfa
    nid <- emitMeta MFreshFlagTyApp [cId, fId, aId, bfId, baId, bfaId, pf, pa, pfa]
    pure (nid, bfa)
emitFreshFlagTy c (TPro d i ts fs) = do
    (pts, bts) <- emitFreshFlagTys c ts
    (pfs, bfs) <- emitFreshFlagTys c fs
    (pall, ball) <- emitFreshBoth bts bfs
    cId <- emitNat c
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    fsId <- emitTys fs
    btsId <- emitBool bts
    bfsId <- emitBool bfs
    ballId <- emitBool ball
    nid <- emitMeta MFreshFlagTyPro [cId, dId, iId, tsId, fsId, btsId, bfsId, ballId, pts, pfs, pall]
    pure (nid, ball)
emitFreshFlagTy c (TTm e) = do
    (pe, be) <- emitFreshFlagE c e
    cId <- emitNat c
    eId <- emitExpr e
    beId <- emitBool be
    nid <- emitMeta MFreshFlagTyTm [cId, eId, beId, pe]
    pure (nid, be)
emitFreshFlagTy _ other = failDag ("unsupported Ty in freshFlagTy: " ++ take 48 (show other))

emitFreshFlagTys :: Nat -> [Ty] -> DagM (NodeId, Bool)
emitFreshFlagTys c [] = do
    cId <- emitNat c
    nid <- emitMeta MFreshFlagTysNil [cId]
    pure (nid, True)
emitFreshFlagTys c (t : ts) = do
    (pt, bt) <- emitFreshFlagTy c t
    (pts, bts) <- emitFreshFlagTys c ts
    (pall, ball) <- emitFreshBoth bt bts
    cId <- emitNat c
    tId <- emitTy t
    tsId <- emitTys ts
    btId <- emitBool bt
    btsId <- emitBool bts
    ballId <- emitBool ball
    nid <- emitMeta MFreshFlagTysCons [cId, tId, tsId, btId, btsId, ballId, pt, pts, pall]
    pure (nid, ball)

emitFreshFlagE :: Nat -> Expr -> DagM (NodeId, Bool)
emitFreshFlagE c (EMatch m) = do
    cId <- emitNat c
    mId <- emitMatchFlag m
    nid <- emitMeta MFreshFlagEMatch [cId, mId]
    pure (nid, True)
emitFreshFlagE c (EVar x) = do
    (px, b) <- emitFreshIndex c x
    cId <- emitNat c
    xId <- emitNat x
    bId <- emitBool b
    nid <- emitMeta MFreshFlagEVar [cId, xId, bId, px]
    pure (nid, b)
emitFreshFlagE c (EApp f a) = do
    (pf, bf) <- emitFreshFlagE c f
    (pa, ba) <- emitFreshFlagE c a
    (pfa, bfa) <- emitFreshBoth bf ba
    cId <- emitNat c
    fId <- emitExpr f
    aId <- emitExpr a
    bfId <- emitBool bf
    baId <- emitBool ba
    bfaId <- emitBool bfa
    nid <- emitMeta MFreshFlagEApp [cId, fId, aId, bfId, baId, bfaId, pf, pa, pfa]
    pure (nid, bfa)
emitFreshFlagE c (ETApp e t) = do
    (pe, be) <- emitFreshFlagE c e
    (pt, bt) <- emitFreshFlagTy c t
    (pet, bet) <- emitFreshBoth be bt
    cId <- emitNat c
    eId <- emitExpr e
    tId <- emitTy t
    beId <- emitBool be
    btId <- emitBool bt
    betId <- emitBool bet
    nid <- emitMeta MFreshFlagETApp [cId, eId, tId, beId, btId, betId, pe, pt, pet]
    pure (nid, bet)
emitFreshFlagE c (ECon d i ts ord xs [] es) = do
    (pts, bts) <- emitFreshFlagTys c ts
    (pxs, bxs) <- emitFreshFlagTys c xs
    (pes, bes) <- emitFreshFlagEs c es
    (pxe, bxe) <- emitFreshBoth bxs bes
    (pall, ball) <- emitFreshBoth bts bxe
    cId <- emitNat c
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    ordId <- emitSlotTags ord
    xsId <- emitTys xs
    esId <- emitExprs es
    btsId <- emitBool bts
    bxsId <- emitBool bxs
    besId <- emitBool bes
    bxeId <- emitBool bxe
    ballId <- emitBool ball
    nid <- emitMeta MFreshFlagEConNil [cId, dId, iId, tsId, ordId, xsId, esId, btsId, bxsId, besId, bxeId, ballId, pts, pxs, pes, pxe, pall]
    pure (nid, ball)
emitFreshFlagE c (ETy t) = do
    (pt, bt) <- emitFreshFlagTy c t
    cId <- emitNat c
    tId <- emitTy t
    btId <- emitBool bt
    nid <- emitMeta MFreshFlagETy [cId, tId, btId, pt]
    pure (nid, bt)
emitFreshFlagE _ other = failDag ("unsupported Expr in freshFlagE: " ++ take 48 (show other))

emitFreshFlagEs :: Nat -> [Expr] -> DagM (NodeId, Bool)
emitFreshFlagEs c [] = do
    cId <- emitNat c
    nid <- emitMeta MFreshFlagEsNil [cId]
    pure (nid, True)
emitFreshFlagEs c (e : es) = do
    (pe, be) <- emitFreshFlagE c e
    (pes, bes) <- emitFreshFlagEs c es
    (pall, ball) <- emitFreshBoth be bes
    cId <- emitNat c
    eId <- emitExpr e
    esId <- emitExprs es
    beId <- emitBool be
    besId <- emitBool bes
    ballId <- emitBool ball
    nid <- emitMeta MFreshFlagEsCons [cId, eId, esId, beId, besId, ballId, pe, pes, pall]
    pure (nid, ball)

emitAllTagTmLen :: [SlotTag] -> [Expr] -> DagM (NodeId, Bool)
emitAllTagTmLen [] [] = do
    nid <- emitMeta MAllTagTmLenNil []
    pure (nid, True)
emitAllTagTmLen (TagTm : ord) (e : es) = do
    (pId, b) <- emitAllTagTmLen ord es
    ordId <- emitSlotTags ord
    eId <- emitExpr e
    esId <- emitExprs es
    bId <- emitBool b
    nid <- emitMeta MAllTagTmLenCons [ordId, eId, esId, bId, pId]
    pure (nid, b)
emitAllTagTmLen _ _ = failDag "unsupported non-TagTm constructor slot order in allTagTmLen"

emitReflect :: Expr -> DagM (NodeId, Ty)
emitReflect (EMatch m) = do
    mId <- emitMatchFlag m
    nid <- emitMeta MReflectMatch [mId]
    pure (nid, TTm (EMatch m))
emitReflect (EVar x) = do
    xId <- emitNat x
    nid <- emitMeta MReflectVar [xId]
    pure (nid, TVar x)
emitReflect (ECon d i ts ord [] [] es) = do
    (pAll, ok) <- emitAllTagTmLen ord es
    if ok
        then do
            (pRefs, fs) <- emitReflects es
            dId <- emitNat d
            iId <- emitNat i
            tsId <- emitTys ts
            ordId <- emitSlotTags ord
            esId <- emitExprs es
            fsId <- emitTys fs
            nid <- emitMeta MReflectConPro [dId, iId, tsId, ordId, esId, fsId, pAll, pRefs]
            pure (nid, TPro d i ts fs)
        else do
            dId <- emitNat d
            iId <- emitNat i
            tsId <- emitTys ts
            ordId <- emitSlotTags ord
            esId <- emitExprs es
            nid <- emitMeta MReflectConNonTm [dId, iId, tsId, ordId, esId, pAll]
            pure (nid, TTm (ECon d i ts ord [] [] es))
emitReflect (ECon d i ts ord (x : xs) kos es) = do
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    ordId <- emitSlotTags ord
    xId <- emitTy x
    xsId <- emitTys xs
    kosId <- emitRArgs kos
    esId <- emitExprs es
    nid <- emitMeta MReflectConNonVanillaEx [dId, iId, tsId, ordId, xId, xsId, kosId, esId]
    pure (nid, TTm (ECon d i ts ord (x : xs) kos es))
emitReflect (ECon d i ts ord [] (k : kos) es) = do
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    ordId <- emitSlotTags ord
    kId <- emitRArg k
    kosId <- emitRArgs kos
    esId <- emitExprs es
    nid <- emitMeta MReflectConNonVanillaEq [dId, iId, tsId, ordId, kId, kosId, esId]
    pure (nid, TTm (ECon d i ts ord [] (k : kos) es))
emitReflect (ELam ModeP TMultMany a e) = do
    aId <- emitTy a
    eId <- emitExpr e
    nid <- emitMeta MReflectLam [aId, eId]
    pure (nid, TTm (ELam ModeP TMultMany a e))
emitReflect (ELamR ModeP vis TMultMany a e) = do
    visId <- emitRetVis vis
    aId <- emitTy a
    eId <- emitExpr e
    nid <- emitMeta MReflectLamR [visId, aId, eId]
    pure (nid, TTm (ELamR ModeP vis TMultMany a e))
emitReflect (EApp f e) = do
    fId <- emitExpr f
    eId <- emitExpr e
    nid <- emitMeta MReflectApp [fId, eId]
    pure (nid, TTm (EApp f e))
emitReflect (ETLam ModeP k e) = do
    kId <- emitKind k
    eId <- emitExpr e
    nid <- emitMeta MReflectTLam [kId, eId]
    pure (nid, TTm (ETLam ModeP k e))
emitReflect (ETApp e t) = do
    eId <- emitExpr e
    tId <- emitTy t
    nid <- emitMeta MReflectTApp [eId, tId]
    pure (nid, TTm (ETApp e t))
emitReflect (ECoLam t1 t2 e) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    eId <- emitExpr e
    nid <- emitMeta MReflectCoLam [t1Id, t2Id, eId]
    pure (nid, TTm (ECoLam t1 t2 e))
emitReflect (ECoLamR t1 t2 e) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    eId <- emitExpr e
    nid <- emitMeta MReflectCoLamR [t1Id, t2Id, eId]
    pure (nid, TTm (ECoLamR t1 t2 e))
emitReflect (ECoApp f c) = do
    fId <- emitExpr f
    cId <- emitCo c
    nid <- emitMeta MReflectCoApp [fId, cId]
    pure (nid, TTm (ECoApp f c))
emitReflect (ECoAppR f r) = do
    fId <- emitExpr f
    rId <- emitRCo r
    nid <- emitMeta MReflectCoAppR [fId, rId]
    pure (nid, TTm (ECoAppR f r))
emitReflect (ECast e c) = do
    eId <- emitExpr e
    cId <- emitCo c
    nid <- emitMeta MReflectCast [eId, cId]
    pure (nid, TTm (ECast e c))
emitReflect (ECastR e r) = do
    eId <- emitExpr e
    rId <- emitRCo r
    nid <- emitMeta MReflectCastR [eId, rId]
    pure (nid, TTm (ECastR e r))
emitReflect (ECase TMultMany e r alts) = do
    eId <- emitExpr e
    rId <- emitTy r
    altsId <- emitExprs alts
    nid <- emitMeta MReflectCase [eId, rId, altsId]
    pure (nid, TTm (ECase TMultMany e r alts))
emitReflect (ECaseMatch e r m u) = do
    eId <- emitExpr e
    rId <- emitTy r
    mId <- emitExpr m
    uId <- emitExpr u
    nid <- emitMeta MReflectCaseMatch [eId, rId, mId, uId]
    pure (nid, TTm (ECaseMatch e r m u))
emitReflect (ECaseR TMultMany i e c r alts) = do
    iId <- emitTy i
    eId <- emitExpr e
    cId <- emitCo c
    rId <- emitTy r
    altsId <- emitExprs alts
    nid <- emitMeta MReflectCaseR [iId, eId, cId, rId, altsId]
    pure (nid, TTm (ECaseR TMultMany i e c r alts))
emitReflect (ELet TMultMany a e b) = do
    aId <- emitTy a
    eId <- emitExpr e
    bId <- emitExpr b
    nid <- emitMeta MReflectLet [aId, eId, bId]
    pure (nid, TTm (ELet TMultMany a e b))
emitReflect (EFix a e) = do
    aId <- emitTy a
    eId <- emitExpr e
    nid <- emitMeta MReflectFix [aId, eId]
    pure (nid, TTm (EFix a e))
emitReflect (ETy t) = do
    tId <- emitTy t
    nid <- emitMeta MReflectTy [tId]
    pure (nid, t)
emitReflect (EAbsurd r c) = do
    rId <- emitTy r
    cId <- emitCo c
    nid <- emitMeta MReflectAbsurd [rId, cId]
    pure (nid, TTm (EAbsurd r c))
emitReflect other = failDag ("unsupported Expr in reflect: " ++ take 48 (show other))

emitReflects :: [Expr] -> DagM (NodeId, [Ty])
emitReflects [] = do
    nid <- emitMeta MReflectsNil []
    pure (nid, [])
emitReflects (e : es) = do
    (pe, t) <- emitReflect e
    (pes, ts) <- emitReflects es
    eId <- emitExpr e
    esId <- emitExprs es
    tId <- emitTy t
    tsId <- emitTys ts
    nid <- emitMeta MReflectsCons [eId, esId, tId, tsId, pe, pes]
    pure (nid, t : ts)

emitTagsTmTys :: [Ty] -> DagM (NodeId, [SlotTag])
emitTagsTmTys [] = do
    nid <- emitMeta MTagsTmTysNil []
    pure (nid, [])
emitTagsTmTys (t : ts) = do
    (pId, ord) <- emitTagsTmTys ts
    tId <- emitTy t
    tsId <- emitTys ts
    ordId <- emitSlotTags ord
    nid <- emitMeta MTagsTmTysCons [tId, tsId, ordId, pId]
    pure (nid, TagTm : ord)

emitUnreflect :: Ty -> DagM (NodeId, Expr)
emitUnreflect TMatchability = do
    nid <- emitMeta MUnreflectMatchability []
    pure (nid, ETy TMatchability)
emitUnreflect (TVar x) = do
    xId <- emitNat x
    nid <- emitMeta MUnreflectVar [xId]
    pure (nid, EVar x)
emitUnreflect (TPro d i ts fs) = do
    (pOrd, ord) <- emitTagsTmTys fs
    (pEs, es) <- emitUnreflects fs
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    fsId <- emitTys fs
    ordId <- emitSlotTags ord
    esId <- emitExprs es
    nid <- emitMeta MUnreflectPro [dId, iId, tsId, fsId, ordId, esId, pOrd, pEs]
    pure (nid, ECon d i ts ord [] [] es)
emitUnreflect (TTm e) = do
    eId <- emitExpr e
    nid <- emitMeta MUnreflectTm [eId]
    pure (nid, e)
emitUnreflect (TArr ModeP mf TMultMany a b) = do
    mfId <- emitTy mf
    aId <- emitTy a
    bId <- emitTy b
    nid <- emitMeta MUnreflectArr [mfId, aId, bId]
    pure (nid, ETy (TArr ModeP mf TMultMany a b))
emitUnreflect (TAll ModeP mf k b) = do
    mfId <- emitTy mf
    kId <- emitKind k
    bId <- emitTy b
    nid <- emitMeta MUnreflectAll [mfId, kId, bId]
    pure (nid, ETy (TAll ModeP mf k b))
emitUnreflect (TPi ModeP vis TMultMany a b) = do
    visId <- emitRetVis vis
    aId <- emitTy a
    bId <- emitTy b
    nid <- emitMeta MUnreflectPi [visId, aId, bId]
    pure (nid, ETy (TPi ModeP vis TMultMany a b))
emitUnreflect (TCoArr t1 t2 b) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    nid <- emitMeta MUnreflectCoArr [t1Id, t2Id, bId]
    pure (nid, ETy (TCoArr t1 t2 b))
emitUnreflect (TCoArrR t1 t2 b) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    nid <- emitMeta MUnreflectCoArrR [t1Id, t2Id, bId]
    pure (nid, ETy (TCoArrR t1 t2 b))
emitUnreflect (TCon d) = do
    dId <- emitNat d
    nid <- emitMeta MUnreflectCon [dId]
    pure (nid, ETy (TCon d))
emitUnreflect (TApp f a) = do
    fId <- emitTy f
    aId <- emitTy a
    nid <- emitMeta MUnreflectApp [fId, aId]
    pure (nid, ETy (TApp f a))
emitUnreflect other = failDag ("unsupported Ty in unreflect: " ++ take 48 (show other))

emitUnreflects :: [Ty] -> DagM (NodeId, [Expr])
emitUnreflects [] = do
    nid <- emitMeta MUnreflectsNil []
    pure (nid, [])
emitUnreflects (t : ts) = do
    (pt, e) <- emitUnreflect t
    (pts, es) <- emitUnreflects ts
    tId <- emitTy t
    tsId <- emitTys ts
    eId <- emitExpr e
    esId <- emitExprs es
    nid <- emitMeta MUnreflectsCons [tId, tsId, eId, esId, pt, pts]
    pure (nid, e : es)

emitApplyTyArgs :: Ty -> [Ty] -> DagM (NodeId, Ty)
emitApplyTyArgs f [] = do
    fId <- emitTy f
    nid <- emitMeta MApplyTyArgsNil [fId]
    pure (nid, f)
emitApplyTyArgs f (t : ts) = do
    (pId, res) <- emitApplyTyArgs (TApp f t) ts
    fId <- emitTy f
    tId <- emitTy t
    tsId <- emitTys ts
    resId <- emitTy res
    nid <- emitMeta MApplyTyArgsCons [fId, tId, tsId, resId, pId]
    pure (nid, res)

emitRevAppendTys :: [Ty] -> [Ty] -> DagM (NodeId, [Ty])
emitRevAppendTys [] acc = do
    accId <- emitTys acc
    nid <- emitMeta MRevAppendTysNil [accId]
    pure (nid, acc)
emitRevAppendTys (t : ts) acc = do
    (pId, res) <- emitRevAppendTys ts (t : acc)
    tId <- emitTy t
    tsId <- emitTys ts
    accId <- emitTys acc
    resId <- emitTys res
    nid <- emitMeta MRevAppendTysCons [tId, tsId, accId, resId, pId]
    pure (nid, res)

emitTyArgs :: [Ty] -> DagM (NodeId, [Arg])
emitTyArgs [] = do
    nid <- emitMeta MTyArgsNil []
    pure (nid, [])
emitTyArgs (t : ts) = do
    (pId, args) <- emitTyArgs ts
    tId <- emitTy t
    tsId <- emitTys ts
    argsId <- emitArgs args
    nid <- emitMeta MTyArgsCons [tId, tsId, argsId, pId]
    pure (nid, ArgTy t : args)

emitSlotOrder :: [Slot] -> DagM (NodeId, [SlotTag])
emitSlotOrder [] = do
    nid <- emitMeta MSlotOrderNil []
    pure (nid, [])
emitSlotOrder (SEx KType : ss) = do
    (pId, ord) <- emitSlotOrder ss
    ssId <- emitSlots ss
    ordId <- emitSlotTags ord
    nid <- emitMeta MSlotOrderExType [ssId, ordId, pId]
    pure (nid, TagTy : ord)
emitSlotOrder (SEx (KTy a) : ss) = do
    (pId, ord) <- emitSlotOrder ss
    aId <- emitTy a
    ssId <- emitSlots ss
    ordId <- emitSlotTags ord
    nid <- emitMeta MSlotOrderExTy [aId, ssId, ordId, pId]
    pure (nid, TagTyK : ord)
emitSlotOrder (SEx (KFun m k1 k2) : ss) = do
    (pId, ord) <- emitSlotOrder ss
    mId <- emitTy m
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    ssId <- emitSlots ss
    ordId <- emitSlotTags ord
    nid <- emitMeta MSlotOrderExFun [mId, k1Id, k2Id, ssId, ordId, pId]
    pure (nid, TagTyArr : ord)
emitSlotOrder (SEq (MkEqn l r) : ss) = do
    (pId, ord) <- emitSlotOrder ss
    lId <- emitTy l
    rId <- emitTy r
    ssId <- emitSlots ss
    ordId <- emitSlotTags ord
    nid <- emitMeta MSlotOrderEq [lId, rId, ssId, ordId, pId]
    pure (nid, TagCo : ord)
emitSlotOrder (SEqR (MkEqn l r) : ss) = do
    (pId, ord) <- emitSlotOrder ss
    lId <- emitTy l
    rId <- emitTy r
    ssId <- emitSlots ss
    ordId <- emitSlotTags ord
    nid <- emitMeta MSlotOrderEqR [lId, rId, ssId, ordId, pId]
    pure (nid, TagCo : ord)
emitSlotOrder (SField mp f : ss)
    | Just b <- fieldMultToBool mp = do
        (pId, ord) <- emitSlotOrder ss
        mId <- emitBool b
        fId <- emitTy f
        ssId <- emitSlots ss
        ordId <- emitSlotTags ord
        nid <- emitMeta MSlotOrderField [mId, fId, ssId, ordId, pId]
        pure (nid, TagTm : ord)
emitSlotOrder (other : _) = failDag ("unsupported Slot in slotOrder: " ++ take 48 (show other))

emitDeclKind :: [Kind] -> DagM (NodeId, Kind)
emitDeclKind [] = do
    nid <- emitMeta MDeclKindNil []
    pure (nid, KType)
emitDeclKind (k : ks) = do
    (pId, dk) <- emitDeclKind ks
    kId <- emitKind k
    ksId <- emitKinds ks
    dkId <- emitKind dk
    nid <- emitMeta MDeclKindCons [kId, ksId, dkId, pId]
    pure (nid, KFun (TTm (EMatch Matchable)) k dk)

emitRelEntry :: Entry -> DagM (NodeId, Entry)
emitRelEntry (EType KType) = do
    nid <- emitMeta MRelEntryTypeKType []
    pure (nid, EType KType)
emitRelEntry (EType (KTy a)) = do
    aId <- emitTy a
    nid <- emitMeta MRelEntryTypeKTy [aId]
    pure (nid, ETypeR a)
emitRelEntry (EType (KFun m k1 k2)) = do
    mId <- emitTy m
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    nid <- emitMeta MRelEntryTypeKFun [mId, k1Id, k2Id]
    pure (nid, EType (KFun m k1 k2))
emitRelEntry (EType other) = failDag ("unsupported Kind in relEntry: " ++ take 48 (show other))
emitRelEntry (ETerm a) = do
    aId <- emitTy a
    nid <- emitMeta MRelEntryTerm [aId]
    pure (nid, ETerm a)
emitRelEntry (ERet a) = do
    aId <- emitTy a
    nid <- emitMeta MRelEntryRet [aId]
    pure (nid, ERet a)
emitRelEntry (ECoer t1 t2) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    nid <- emitMeta MRelEntryCoer [t1Id, t2Id]
    pure (nid, ECoer t1 t2)
emitRelEntry (ECoerR t1 t2) = do
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    nid <- emitMeta MRelEntryCoerR [t1Id, t2Id]
    pure (nid, ECoerR t1 t2)
emitRelEntry (ETypeR a) = do
    aId <- emitTy a
    nid <- emitMeta MRelEntryTypeR [aId]
    pure (nid, ETypeR a)
emitRelEntry (ESizeOrd _) = failDag "unsupported Entry ESizeOrd in LF fragment"
emitRelEntry (ESizeSub _ _) = failDag "unsupported Entry ESizeSub in LF fragment"

emitRelCtx :: [Entry] -> DagM (NodeId, [Entry])
emitRelCtx [] = do
    nid <- emitMeta MRelCtxNil []
    pure (nid, [])
emitRelCtx (en : g) = do
    (pe, en') <- emitRelEntry en
    (pg, g') <- emitRelCtx g
    enId <- emitEntry en
    gId <- emitCtx g
    en'Id <- emitEntry en'
    g'Id <- emitCtx g'
    nid <- emitMeta MRelCtxCons [enId, gId, en'Id, g'Id, pe, pg]
    pure (nid, en' : g')

emitMkRetFun :: RetVis -> Ty -> Ty -> DagM (NodeId, Ty)
emitMkRetFun Required a b = do
    (pFr, isFresh) <- emitFreshFlagTy Zero b
    if isFresh
        then do
            (pSub, b') <- emitSubstTy Zero lowerReplVal b
            aId <- emitTy a
            bId <- emitTy b
            b'Id <- emitTy b'
            nid <- emitMeta MMkRetFunReqTrue [aId, bId, b'Id, pFr, pSub]
            pure (nid, TArr ModeP unmatchableTy TMultMany a b')
        else do
            aId <- emitTy a
            bId <- emitTy b
            nid <- emitMeta MMkRetFunReqFalse [aId, bId, pFr]
            pure (nid, TPi ModeP Required TMultMany a b)
emitMkRetFun Specified a b = do
    aId <- emitTy a
    bId <- emitTy b
    nid <- emitMeta MMkRetFunSpec [aId, bId]
    pure (nid, TPi ModeP Specified TMultMany a b)
emitMkRetFun Inferred a b = do
    aId <- emitTy a
    bId <- emitTy b
    nid <- emitMeta MMkRetFunInf [aId, bId]
    pure (nid, TPi ModeP Inferred TMultMany a b)
emitMkRetFun Dictionary a b = do
    aId <- emitTy a
    bId <- emitTy b
    nid <- emitMeta MMkRetFunDict [aId, bId]
    pure (nid, TPi ModeP Dictionary TMultMany a b)

emitGaltTy :: [Slot] -> [Arg] -> Ty -> DagM (NodeId, Ty)
emitGaltTy [] env r = do
    envId <- emitArgs env
    rId <- emitTy r
    nid <- emitMeta MGaltTyNil [envId, rId]
    pure (nid, r)
emitGaltTy (SEx k : slots) env r = do
    (pk, k') <- emitSubstParamsKindD Zero env k
    (pse, senv) <- emitShiftArgs Zero env
    (psr, sr) <- emitShiftTy Zero r
    (pg, body) <- emitGaltTy slots (ArgTy (TVar Zero) : senv) sr
    kId <- emitKind k
    slotsId <- emitSlots slots
    envId <- emitArgs env
    rId <- emitTy r
    k'Id <- emitKind k'
    senvId <- emitArgs senv
    srId <- emitTy sr
    bodyId <- emitTy body
    nid <- emitMeta MGaltTyEx [kId, slotsId, envId, rId, k'Id, senvId, srId, bodyId, pk, pse, psr, pg]
    pure (nid, TAll ModeP unmatchableTy k' body)
emitGaltTy (SEq (MkEqn l rt) : slots) env r = do
    (pl, l') <- emitSubstParamsD Zero env l
    (prt, rt') <- emitSubstParamsD Zero env rt
    (pse, senv) <- emitShiftArgs Zero env
    (psr, sr) <- emitShiftTy Zero r
    (pg, body) <- emitGaltTy slots (ArgCo (CoVar Zero) : senv) sr
    lId <- emitTy l
    rtId <- emitTy rt
    slotsId <- emitSlots slots
    envId <- emitArgs env
    rId <- emitTy r
    l'Id <- emitTy l'
    rt'Id <- emitTy rt'
    senvId <- emitArgs senv
    srId <- emitTy sr
    bodyId <- emitTy body
    nid <- emitMeta MGaltTyEq [lId, rtId, slotsId, envId, rId, l'Id, rt'Id, senvId, srId, bodyId, pl, prt, pse, psr, pg]
    pure (nid, TCoArr l' rt' body)
emitGaltTy (SEqR (MkEqn l rt) : slots) env r = do
    (pl, l') <- emitSubstParamsD Zero env l
    (prt, rt') <- emitSubstParamsD Zero env rt
    (pse, senv) <- emitShiftArgs Zero env
    (psr, sr) <- emitShiftTy Zero r
    (pg, body) <- emitGaltTy slots senv sr
    lId <- emitTy l
    rtId <- emitTy rt
    slotsId <- emitSlots slots
    envId <- emitArgs env
    rId <- emitTy r
    l'Id <- emitTy l'
    rt'Id <- emitTy rt'
    senvId <- emitArgs senv
    srId <- emitTy sr
    bodyId <- emitTy body
    nid <- emitMeta MGaltTyEqR [lId, rtId, slotsId, envId, rId, l'Id, rt'Id, senvId, srId, bodyId, pl, prt, pse, psr, pg]
    pure (nid, TCoArrR l' rt' body)
emitGaltTy (SField mp f : slots) env r
    | Just b <- fieldMultToBool mp = do
        (pf, f') <- emitSubstParamsD Zero env f
        (pse, senv) <- emitShiftArgs Zero env
        (psr, sr) <- emitShiftTy Zero r
        (pg, body) <- emitGaltTy slots (ArgTy (TVar Zero) : senv) sr
        (pmk, res) <- emitMkRetFun Required f' body
        mId <- emitBool b
        fId <- emitTy f
        slotsId <- emitSlots slots
        envId <- emitArgs env
        rId <- emitTy r
        f'Id <- emitTy f'
        senvId <- emitArgs senv
        srId <- emitTy sr
        bodyId <- emitTy body
        resId <- emitTy res
        nid <- emitMeta MGaltTyField [mId, fId, slotsId, envId, rId, f'Id, senvId, srId, bodyId, resId, pf, pse, psr, pg, pmk]
        pure (nid, res)
emitGaltTy (SField _ _ : _) _ _ = failDag "unsupported SField multiplicity in galtTy"
emitGaltTy (SPrimField _ : _) _ _ = failDag "unsupported SPrimField in galtTy"
emitGaltTy (SSizeOrd _ _ _ _ : _) _ _ = failDag "unsupported SSizeOrd in galtTy"

emitAltTy :: [Ty] -> [Arg] -> Ty -> Nat -> Nat -> [Ty] -> Ty -> [Ty] -> DagM (NodeId, Ty)
emitAltTy [] env i d j ts r acc = do
    (pracc, racc) <- emitRevAppendTys acc []
    (psr, sr) <- emitShiftTy Zero r
    envId <- emitArgs env
    iId <- emitTy i
    dId <- emitNat d
    jId <- emitNat j
    tsId <- emitTys ts
    rId <- emitTy r
    accId <- emitTys acc
    raccId <- emitTys racc
    srId <- emitTy sr
    nid <- emitMeta MAltTyNil [envId, iId, dId, jId, tsId, rId, accId, raccId, srId, pracc, psr]
    pure (nid, TCoArr i (TPro d j ts racc) sr)
emitAltTy (f : fs) env i d j ts r acc = do
    (pf, f') <- emitSubstParamsD Zero env f
    (pse, senv) <- emitShiftArgs Zero env
    (psi, si) <- emitShiftTy Zero i
    (psts, sts) <- emitShiftTys Zero ts
    (psr, sr) <- emitShiftTy Zero r
    (psacc, sacc) <- emitShiftTys Zero acc
    (pbody, body) <- emitAltTy fs (ArgTy (TVar Zero) : senv) si d j sts sr (TVar Zero : sacc)
    fId <- emitTy f
    fsId <- emitTys fs
    envId <- emitArgs env
    iId <- emitTy i
    dId <- emitNat d
    jId <- emitNat j
    tsId <- emitTys ts
    rId <- emitTy r
    accId <- emitTys acc
    f'Id <- emitTy f'
    senvId <- emitArgs senv
    siId <- emitTy si
    stsId <- emitTys sts
    srId <- emitTy sr
    saccId <- emitTys sacc
    bodyId <- emitTy body
    nid <-
        emitMeta
            MAltTyCons
            [ fId
            , fsId
            , envId
            , iId
            , dId
            , jId
            , tsId
            , rId
            , accId
            , f'Id
            , senvId
            , siId
            , stsId
            , srId
            , saccId
            , bodyId
            , pf
            , pse
            , psi
            , psts
            , psr
            , psacc
            , pbody
            ]
    pure (nid, TPi ModeP Required TMultMany f' body)

-- ---------------------------------------------------------------------------
-- Core judgment emitters (all 91 JudgeRules in LFReflectSig)
-- ---------------------------------------------------------------------------

emitLookupEntry :: [Entry] -> Nat -> LookupEntry g x en -> DagM (NodeId, Entry)
emitLookupEntry (en : g) Zero EHere = do
    (pShift, en') <- emitShiftEntry Zero en
    enId <- emitEntry en
    gId <- emitCtx g
    en'Id <- emitEntry en'
    nid <- emitJudge JEHere [enId, gId, en'Id, pShift]
    pure (nid, en')
emitLookupEntry (b : g) (Succ x) (EThere p) = do
    (pLk, en) <- emitLookupEntry g x p
    (pShift, en') <- emitShiftEntry Zero en
    bId <- emitEntry b
    gId <- emitCtx g
    xId <- emitNat x
    enId <- emitEntry en
    en'Id <- emitEntry en'
    nid <- emitJudge JEThere [bId, gId, xId, enId, en'Id, pLk, pShift]
    pure (nid, en')
emitLookupEntry _ _ _ = failDag "internal error: mismatched context/index in emitLookupEntry"

emitSigLookup :: Sig -> Nat -> Lookup sig d decl -> DagM (NodeId, Decl)
emitSigLookup sig d _ =
    let idx = natToInt d
     in case drop idx sig of
            (decl : _) -> do
                nid <- emitSigDecl idx
                pure (nid, decl)
            [] -> failDag ("internal error: signature lookup index out of range: " ++ show idx)

emitLookupCon :: [Con] -> Nat -> Lookup cs i c -> DagM (NodeId, Con)
emitLookupCon (c : cs) Zero LHere = do
    cId <- emitCon c
    csId <- emitCons cs
    nid <- emitJudge JLConHere [cId, csId]
    pure (nid, c)
emitLookupCon (c0 : cs) (Succ i) (LThere p) = do
    (pLk, c) <- emitLookupCon cs i p
    c0Id <- emitCon c0
    csId <- emitCons cs
    iId <- emitNat i
    cId <- emitCon c
    nid <- emitJudge JLConThere [c0Id, csId, iId, cId, pLk]
    pure (nid, c)
emitLookupCon _ _ _ = failDag "internal error: mismatched constructor list in emitLookupCon"

emitLookupTy :: [Ty] -> Nat -> Lookup ts k t -> DagM (NodeId, Ty)
emitLookupTy (t : ts) Zero LHere = do
    tId <- emitTy t
    tsId <- emitTys ts
    nid <- emitJudge JLTyHere [tId, tsId]
    pure (nid, t)
emitLookupTy (t0 : ts) (Succ k) (LThere p) = do
    (pLk, t) <- emitLookupTy ts k p
    t0Id <- emitTy t0
    tsId <- emitTys ts
    kId <- emitNat k
    tId <- emitTy t
    nid <- emitJudge JLTyThere [t0Id, tsId, kId, tId, pLk]
    pure (nid, t)
emitLookupTy _ _ _ = failDag "internal error: mismatched type list in emitLookupTy"

emitTypeRetKind :: Kind -> TypeRetKind k -> DagM NodeId
emitTypeRetKind KType TRKType = emitJudge JTRKType []
emitTypeRetKind (KFun m k1 k2) TRKFun = do
    mId <- emitTy m
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    emitJudge JTRKFun [mId, k1Id, k2Id]
emitTypeRetKind _ TRKCoFun = failDag "unsupported TypeRetKind TRKCoFun in LF fragment"
emitTypeRetKind _ _ = failDag "internal error: mismatched kind in emitTypeRetKind"

emitFieldsOf :: [Slot] -> FieldsOf slots mpis fs -> DagM (NodeId, [Ty])
emitFieldsOf [] FieldsOfNil = do
    nid <- emitJudge JFieldsOfNil []
    pure (nid, [])
emitFieldsOf (SField mp f : slots) (FieldsOfCons p)
    | Just b <- fieldMultToBool mp = do
        (pFo, fs) <- emitFieldsOf slots p
        mId <- emitBool b
        fId <- emitTy f
        slotsId <- emitSlots slots
        fsId <- emitTys fs
        nid <- emitJudge JFieldsOfCons [mId, fId, slotsId, fsId, pFo]
        pure (nid, f : fs)
emitFieldsOf (SField _ _ : _) (FieldsOfCons _) = failDag "unsupported SField multiplicity in emitFieldsOf"
emitFieldsOf _ _ = failDag "internal error: mismatched slots in emitFieldsOf"

emitNeqNat :: Nat -> Nat -> DagM NodeId
emitNeqNat Zero (Succ n) = do
    nId <- emitNat n
    emitJudge JNeqZeroSucc [nId]
emitNeqNat (Succ n) Zero = do
    nId <- emitNat n
    emitJudge JNeqSuccZero [nId]
emitNeqNat (Succ a) (Succ b) = do
    pId <- emitNeqNat a b
    aId <- emitNat a
    bId <- emitNat b
    emitJudge JNeqSuccSucc [aId, bId, pId]
emitNeqNat Zero Zero = failDag "internal error: equal naturals in emitNeqNat"

emitNeq :: Nat -> Nat -> Neq a b -> DagM NodeId
emitNeq a b _ = emitNeqNat a b

emitApart :: Ty -> Ty -> Apart t1 t2 -> DagM NodeId
emitApart (TPro d1 i ts1 fs1) (TPro d2 j ts2 fs2) (ApartPro neq) = do
    pNeq <- emitNeq i j neq
    d1Id <- emitNat d1
    iId <- emitNat i
    ts1Id <- emitTys ts1
    fs1Id <- emitTys fs1
    d2Id <- emitNat d2
    jId <- emitNat j
    ts2Id <- emitTys ts2
    fs2Id <- emitTys fs2
    emitJudge JApartPro [d1Id, iId, ts1Id, fs1Id, d2Id, jId, ts2Id, fs2Id, pNeq]
emitApart (TCon d1) (TCon d2) (ApartCon neq) = do
    pNeq <- emitNeq d1 d2 neq
    d1Id <- emitNat d1
    d2Id <- emitNat d2
    emitJudge JApartCon [d1Id, d2Id, pNeq]
emitApart (TTm (EMatch Matchable)) (TTm (EMatch Unmatchable)) (ApartMatch _) =
    emitJudge JApartMatchMU []
emitApart (TTm (EMatch Unmatchable)) (TTm (EMatch Matchable)) (ApartMatch _) =
    emitJudge JApartMatchUM []
emitApart _ _ other = case other of
    ApartLit _ _ -> failDag "unsupported Apart ApartLit in LF fragment"
    ApartArrMatch _ -> failDag "unsupported Apart ApartArrMatch in LF fragment"
    ApartHead _ _ _ -> failDag "unsupported Apart ApartHead in LF fragment"
    _ -> failDag "internal error: mismatched types in emitApart"

emitWfKind :: Sig -> [Entry] -> Kind -> WfKind sig g k -> DagM NodeId
emitWfKind _ g KType WfKType = do
    gId <- emitCtx g
    emitJudge JWfKType [gId]
emitWfKind sig g (KTy a) (WfKTy da) = do
    (pDa, _) <- emitHasKind sig g a da
    gId <- emitCtx g
    aId <- emitTy a
    emitJudge JWfKTy [gId, aId, pDa]
emitWfKind sig g (KFun m k1 k2) (WfKFun dm wk1 wk2 trk) = do
    (pDm, _) <- emitHasKind sig g m dm
    pWk1 <- emitWfKind sig g k1 wk1
    pWk2 <- emitWfKind sig (EType k1 : g) k2 wk2
    pTrk <- emitTypeRetKind k2 trk
    gId <- emitCtx g
    mId <- emitTy m
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    emitJudge JWfKFun [gId, mId, k1Id, k2Id, pDm, pWk1, pWk2, pTrk]
emitWfKind _ _ _ WfKPrimIndex = failDag "unsupported WfKind WfKPrimIndex in LF fragment"
emitWfKind _ _ _ (WfKCoFun _ _ _ _) = failDag "unsupported WfKind WfKCoFun in LF fragment"
emitWfKind _ _ _ _ = failDag "internal error: mismatched kind in emitWfKind"

emitHasKind :: Sig -> [Entry] -> Ty -> HasKind sig g t k -> DagM (NodeId, Kind)
emitHasKind _ g (TVar x) (KVarT p) = do
    (pLk, en) <- emitLookupEntry g x p
    case en of
        EType k -> do
            gId <- emitCtx g
            xId <- emitNat x
            kId <- emitKind k
            nid <- emitJudge JKVarT [gId, xId, kId, pLk]
            pure (nid, k)
        _ -> failDag "internal error: KVarT lookup did not yield EType"
emitHasKind _ g (TVar x) (KVarTR p) = do
    (pLk, en) <- emitLookupEntry g x p
    case en of
        ETypeR a -> do
            gId <- emitCtx g
            xId <- emitNat x
            aId <- emitTy a
            nid <- emitJudge JKVarTR [gId, xId, aId, pLk]
            pure (nid, KTy a)
        _ -> failDag "internal error: KVarTR lookup did not yield ETypeR"
emitHasKind _ g (TVar x) (KVarR p) = do
    (pLk, en) <- emitLookupEntry g x p
    case en of
        ERet a -> do
            gId <- emitCtx g
            xId <- emitNat x
            aId <- emitTy a
            nid <- emitJudge JKVarR [gId, xId, aId, pLk]
            pure (nid, KTy a)
        _ -> failDag "internal error: KVarR lookup did not yield ERet"
emitHasKind _ g (TVar x) (KVarO p) = do
    (pLk, en) <- emitLookupEntry g x p
    case en of
        ETerm a -> do
            gId <- emitCtx g
            xId <- emitNat x
            aId <- emitTy a
            nid <- emitJudge JKVarO [gId, xId, aId, pLk]
            pure (nid, KTy a)
        _ -> failDag "internal error: KVarO lookup did not yield ETerm"
emitHasKind _ g TMatchability KMatchability = do
    gId <- emitCtx g
    nid <- emitJudge JKMatchability [gId]
    pure (nid, KType)
emitHasKind sig g (TArr ModeP mf TMultMany a b) (KArr dmf _ da db) = do
    (pMf, _) <- emitHasKind sig g mf dmf
    (pA, _) <- emitHasKind sig g a da
    (pB, _) <- emitHasKind sig g b db
    gId <- emitCtx g
    mfId <- emitTy mf
    aId <- emitTy a
    bId <- emitTy b
    nid <- emitJudge JKArr [gId, mfId, aId, bId, pMf, pA, pB]
    pure (nid, KType)
emitHasKind sig g (TAll ModeP mf k b) (KAll dmf wk db) = do
    (pMf, _) <- emitHasKind sig g mf dmf
    pWk <- emitWfKind sig g k wk
    (pB, _) <- emitHasKind sig (EType k : g) b db
    gId <- emitCtx g
    mfId <- emitTy mf
    kId <- emitKind k
    bId <- emitTy b
    nid <- emitJudge JKAll [gId, mfId, kId, bId, pMf, pWk, pB]
    pure (nid, KType)
emitHasKind sig g (TPi ModeP vis TMultMany a b) (KPi _ _ da db) = do
    (pMk, _) <- emitMkRetFun vis a b
    (pA, _) <- emitHasKind sig g a da
    (pB, _) <- emitHasKind sig (ERet a : g) b db
    gId <- emitCtx g
    visId <- emitRetVis vis
    aId <- emitTy a
    bId <- emitTy b
    nid <- emitJudge JKPi [gId, visId, aId, bId, pMk, pA, pB]
    pure (nid, KType)
emitHasKind sig g (TCoArr t1 t2 b) (KCoArr d1 d2 db) = do
    (p1, k1) <- emitHasKind sig g t1 d1
    (p2, k2) <- emitHasKind sig g t2 d2
    (pB, _) <- emitHasKind sig (ECoer t1 t2 : g) b db
    gId <- emitCtx g
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    nid <- emitJudge JKCoArr [gId, t1Id, t2Id, bId, k1Id, k2Id, p1, p2, pB]
    pure (nid, KType)
emitHasKind sig g (TCoArrR t1 t2 b) (KCoArrR d1 d2 db) = do
    (p1, _) <- emitHasKind sig g t1 d1
    (p2, _) <- emitHasKind sig g t2 d2
    (pB, _) <- emitHasKind sig (ECoerR t1 t2 : g) b db
    gId <- emitCtx g
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    bId <- emitTy b
    nid <- emitJudge JKCoArrR [gId, t1Id, t2Id, bId, p1, p2, pB]
    pure (nid, KType)
emitHasKind sig g (TCon d) (KCon pSig) = do
    (pLk, decl) <- emitSigLookup sig d pSig
    case decl of
        MkDecl ks cs -> do
            (pDk, dk) <- emitDeclKind ks
            (pSub, k) <- emitSubstParamsKindD Zero [] dk
            gId <- emitCtx g
            dId <- emitNat d
            ksId <- emitKinds ks
            csId <- emitCons cs
            dkId <- emitKind dk
            kId <- emitKind k
            nid <- emitJudge JKConData [gId, dId, ksId, csId, dkId, kId, pLk, pDk, pSub]
            pure (nid, k)
        MkNewDecl ks rep -> do
            (pDk, dk) <- emitDeclKind ks
            (pSub, k) <- emitSubstParamsKindD Zero [] dk
            gId <- emitCtx g
            dId <- emitNat d
            ksId <- emitKinds ks
            repId <- emitTy rep
            dkId <- emitKind dk
            kId <- emitKind k
            nid <- emitJudge JKConNew [gId, dId, ksId, repId, dkId, kId, pLk, pDk, pSub]
            pure (nid, k)
        MkCoDecl _ _ -> failDag "unsupported MkCoDecl in KCon"
        MkFamilyDecl _ _ _ -> failDag "unsupported MkFamilyDecl in KCon"
emitHasKind sig g (TApp f a) (KApp df da trk) = do
    (pF, kf) <- emitHasKind sig g f df
    case kf of
        KFun m k1 k2 -> do
            (pA, _) <- emitHasKind sig g a da
            pTrk <- emitTypeRetKind k2 trk
            (pUn, ua) <- emitUnreflect a
            (pRef, ra) <- emitReflect ua
            let repl = Repl ra (RANom (CoRefl unitBody)) ua
            (pSub, k') <- emitSubstKind Zero repl k2
            gId <- emitCtx g
            fId <- emitTy f
            aId <- emitTy a
            mId <- emitTy m
            k1Id <- emitKind k1
            k2Id <- emitKind k2
            uaId <- emitExpr ua
            raId <- emitTy ra
            k'Id <- emitKind k'
            nid <- emitJudge JKApp [gId, fId, aId, mId, k1Id, k2Id, uaId, raId, k'Id, pF, pA, pTrk, pUn, pRef, pSub]
            pure (nid, k')
        _ -> failDag "internal error: KApp function did not yield KFun"
emitHasKind sig g (TPro d i ts fs) (KPro (LookupAlg ld AlgInd) ka lc fo kf) = do
    (pSig, decl) <- emitSigLookup sig d ld
    case decl of
        MkDecl ks cs -> do
            pKa <- emitKArgs sig g ts ks [] ka
            (pLc, con) <- emitLookupCon cs i lc
            case con of
                MkCon slots -> do
                    (pFo, fts) <- emitFieldsOf slots fo
                    (pRev, rts) <- emitRevAppendTys ts []
                    (pTa, env) <- emitTyArgs rts
                    pKf <- emitKFields sig g fs fts env kf
                    (pApp, res) <- emitApplyTyArgs (TCon d) ts
                    gId <- emitCtx g
                    dId <- emitNat d
                    iId <- emitNat i
                    tsId <- emitTys ts
                    fsId <- emitTys fs
                    ksId <- emitKinds ks
                    csId <- emitCons cs
                    slotsId <- emitSlots slots
                    ftsId <- emitTys fts
                    rtsId <- emitTys rts
                    envId <- emitArgs env
                    resId <- emitTy res
                    nid <- emitJudge JKPro [gId, dId, iId, tsId, fsId, ksId, csId, slotsId, ftsId, rtsId, envId, resId, pSig, pKa, pLc, pFo, pRev, pTa, pKf, pApp]
                    pure (nid, KTy res)
        _ -> failDag "internal error: KPro declaration is not MkDecl"
emitHasKind sig g (TTm e) (KTm de _) = do
    (pRel, rg) <- emitRelCtx g
    (pDe, a) <- emitHasType sig rg e de
    (pRef, _) <- emitReflect e
    gId <- emitCtx g
    rgId <- emitCtx rg
    eId <- emitExpr e
    aId <- emitTy a
    nid <- emitJudge JKTm [gId, rgId, eId, aId, pRel, pDe, pRef]
    pure (nid, KTy a)
emitHasKind _ _ _ (KHidden _ _) = failDag "unsupported HasKind KHidden in LF fragment"
emitHasKind _ _ _ (KFamily _ _) = failDag "unsupported HasKind KFamily in LF fragment"
emitHasKind _ _ _ KPrim = failDag "unsupported HasKind KPrim in LF fragment"
emitHasKind _ _ _ (KArrPrim _ _ _) = failDag "unsupported HasKind KArrPrim in LF fragment"
emitHasKind _ _ _ (KExists _ _) = failDag "unsupported HasKind KExists in LF fragment"
emitHasKind _ _ _ (KCApp _ _ _) = failDag "unsupported HasKind KCApp in LF fragment"
emitHasKind _ _ _ (KCast _ _ _) = failDag "unsupported HasKind KCast in LF fragment"
emitHasKind _ _ t _ = failDag ("internal error: mismatched type in emitHasKind: " ++ take 48 (show t))

emitKArgs :: Sig -> [Entry] -> [Ty] -> [Kind] -> [Ty] -> KArgs sig g ts ks env -> DagM NodeId
emitKArgs _ g [] [] env KArgsNil = do
    gId <- emitCtx g
    envId <- emitTys env
    emitJudge JKArgsNil [gId, envId]
emitKArgs sig g (t : ts) (k : ks) env (KArgsCons dt rest) = do
    (pTa, aenv) <- emitTyArgs env
    (pSub, k') <- emitSubstParamsKindD Zero aenv k
    (pDt, _) <- emitHasKind sig g t dt
    pRest <- emitKArgs sig g ts ks (t : env) rest
    gId <- emitCtx g
    tId <- emitTy t
    tsId <- emitTys ts
    kId <- emitKind k
    ksId <- emitKinds ks
    envId <- emitTys env
    aenvId <- emitArgs aenv
    k'Id <- emitKind k'
    emitJudge JKArgsCons [gId, tId, tsId, kId, ksId, envId, aenvId, k'Id, pTa, pSub, pDt, pRest]
emitKArgs _ _ _ _ _ _ = failDag "internal error: mismatched KArgs"

emitKFields :: Sig -> [Entry] -> [Ty] -> [Ty] -> [Arg] -> KFields sig g fs fts env -> DagM NodeId
emitKFields _ g [] [] env KFieldsNil = do
    gId <- emitCtx g
    envId <- emitArgs env
    emitJudge JKFieldsNil [gId, envId]
emitKFields sig g (t : fs) (ft : fts) env (KFieldsCons dt rest) = do
    (pSub, ft') <- emitSubstParamsD Zero env ft
    (pDt, _) <- emitHasKind sig g t dt
    pRest <- emitKFields sig g fs fts (ArgTy t : env) rest
    gId <- emitCtx g
    tId <- emitTy t
    fsId <- emitTys fs
    ftId <- emitTy ft
    ftsId <- emitTys fts
    envId <- emitArgs env
    ft'Id <- emitTy ft'
    emitJudge JKFieldsCons [gId, tId, fsId, ftId, ftsId, envId, ft'Id, pSub, pDt, pRest]
emitKFields _ _ _ _ _ _ = failDag "internal error: mismatched KFields"

emitCoArgs :: Sig -> [Entry] -> [Co] -> CoArgs sig g kos ts1 ts2 -> DagM (NodeId, [Ty], [Ty])
emitCoArgs _ g [] CoArgsNil = do
    gId <- emitCtx g
    nid <- emitJudge JCoArgsNil [gId]
    pure (nid, [], [])
emitCoArgs sig g (co : kos) (CoArgsCons dc rest) = do
    (pDc, t1, t2) <- emitCoHas sig g co dc
    (pRest, ts1, ts2) <- emitCoArgs sig g kos rest
    gId <- emitCtx g
    coId <- emitCo co
    kosId <- emitCos kos
    t1Id <- emitTy t1
    ts1Id <- emitTys ts1
    t2Id <- emitTy t2
    ts2Id <- emitTys ts2
    nid <- emitJudge JCoArgsCons [gId, coId, kosId, t1Id, ts1Id, t2Id, ts2Id, pDc, pRest]
    pure (nid, t1 : ts1, t2 : ts2)
emitCoArgs _ _ _ _ = failDag "internal error: mismatched CoArgs"

emitCoHas :: Sig -> [Entry] -> Co -> CoHas sig g co t1 t2 -> DagM (NodeId, Ty, Ty)
emitCoHas sig g (CoRefl t) (CRefl dk) = do
    (pK, k) <- emitHasKind sig g t dk
    gId <- emitCtx g
    tId <- emitTy t
    kId <- emitKind k
    nid <- emitJudge JCRefl [gId, tId, kId, pK]
    pure (nid, t, t)
emitCoHas sig g (CoSym co) (CSym dc) = do
    (pDc, t1, t2) <- emitCoHas sig g co dc
    gId <- emitCtx g
    coId <- emitCo co
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    nid <- emitJudge JCSym [gId, coId, t1Id, t2Id, pDc]
    pure (nid, t2, t1)
emitCoHas sig g (CoTrans c1 c2) (CTrans d1 d2) = do
    (p1, t1, t2) <- emitCoHas sig g c1 d1
    (p2, _, t3) <- emitCoHas sig g c2 d2
    gId <- emitCtx g
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    t3Id <- emitTy t3
    nid <- emitJudge JCTrans [gId, c1Id, c2Id, t1Id, t2Id, t3Id, p1, p2]
    pure (nid, t1, t3)
emitCoHas _ g (CoVar x) (CVar p) = do
    (pLk, en) <- emitLookupEntry g x p
    case en of
        ECoer t1 t2 -> do
            gId <- emitCtx g
            xId <- emitNat x
            t1Id <- emitTy t1
            t2Id <- emitTy t2
            nid <- emitJudge JCVar [gId, xId, t1Id, t2Id, pLk]
            pure (nid, t1, t2)
        _ -> failDag "internal error: CVar lookup did not yield ECoer"
emitCoHas sig g (CoCon d kos) (CCon dargs dk1 dk2) = do
    (pArgs, ts1, ts2) <- emitCoArgs sig g kos dargs
    (pU1, u1) <- emitApplyTyArgs (TCon d) ts1
    (pU2, u2) <- emitApplyTyArgs (TCon d) ts2
    gId <- emitCtx g
    dId <- emitNat d
    kosId <- emitCos kos
    ts1Id <- emitTys ts1
    ts2Id <- emitTys ts2
    u1Id <- emitTy u1
    u2Id <- emitTy u2
    (pK1, k1) <- emitHasKind sig g u1 dk1
    (pK2, k2) <- emitHasKind sig g u2 dk2
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    nid <- emitJudge JCCon [gId, dId, kosId, ts1Id, ts2Id, u1Id, u2Id, k1Id, k2Id, pArgs, pU1, pU2, pK1, pK2]
    pure (nid, u1, u2)
emitCoHas sig g (CoApp c1 c2) (CApp dc1 dc2 dk1 dk2) = do
    (pC1, f1, f2) <- emitCoHas sig g c1 dc1
    (pC2, a1, a2) <- emitCoHas sig g c2 dc2
    (pK1, k1) <- emitHasKind sig g (TApp f1 a1) dk1
    (pK2, k2) <- emitHasKind sig g (TApp f2 a2) dk2
    gId <- emitCtx g
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    f1Id <- emitTy f1
    a1Id <- emitTy a1
    f2Id <- emitTy f2
    a2Id <- emitTy a2
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    nid <- emitJudge JCApp [gId, c1Id, c2Id, f1Id, a1Id, f2Id, a2Id, k1Id, k2Id, pC1, pC2, pK1, pK2]
    pure (nid, TApp f1 a1, TApp f2 a2)
emitCoHas sig g (CoPro d i ts kos) (CPro dargs dk1 dk2) = do
    (pArgs, fs1, fs2) <- emitCoArgs sig g kos dargs
    gId <- emitCtx g
    dId <- emitNat d
    iId <- emitNat i
    tsId <- emitTys ts
    kosId <- emitCos kos
    fs1Id <- emitTys fs1
    fs2Id <- emitTys fs2
    (pK1, k1) <- emitHasKind sig g (TPro d i ts fs1) dk1
    (pK2, k2) <- emitHasKind sig g (TPro d i ts fs2) dk2
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    nid <- emitJudge JCPro [gId, dId, iId, tsId, kosId, fs1Id, fs2Id, k1Id, k2Id, pArgs, pK1, pK2]
    pure (nid, TPro d i ts fs1, TPro d i ts fs2)
emitCoHas sig g (CoNth k co) (CNthPro dc l1 l2) = do
    (pDc, u1, u2) <- emitCoHas sig g co dc
    case (u1, u2) of
        (TPro d1 i1 ts1 fs1, TPro d2 i2 ts2 fs2) -> do
            (pL1, f1) <- emitLookupTy fs1 k l1
            (pL2, f2) <- emitLookupTy fs2 k l2
            gId <- emitCtx g
            coId <- emitCo co
            d1Id <- emitNat d1
            i1Id <- emitNat i1
            ts1Id <- emitTys ts1
            fs1Id <- emitTys fs1
            d2Id <- emitNat d2
            i2Id <- emitNat i2
            ts2Id <- emitTys ts2
            fs2Id <- emitTys fs2
            kId <- emitNat k
            f1Id <- emitTy f1
            f2Id <- emitTy f2
            nid <- emitJudge JCNthPro [gId, coId, d1Id, i1Id, ts1Id, fs1Id, d2Id, i2Id, ts2Id, fs2Id, kId, f1Id, f2Id, pDc, pL1, pL2]
            pure (nid, f1, f2)
        _ -> failDag "internal error: CNthPro endpoints are not TPro"
emitCoHas sig g (CoArr ModeP mf (CoRefl TMultMany) c1 c2) (CArr dmf _ d1 d2) = do
    (pMf, _) <- emitHasKind sig g mf dmf
    (p1, a1, a2) <- emitCoHas sig g c1 d1
    (p2, b1, b2) <- emitCoHas sig g c2 d2
    gId <- emitCtx g
    mfId <- emitTy mf
    c1Id <- emitCo c1
    c2Id <- emitCo c2
    a1Id <- emitTy a1
    a2Id <- emitTy a2
    b1Id <- emitTy b1
    b2Id <- emitTy b2
    nid <- emitJudge JCArr [gId, mfId, c1Id, c2Id, a1Id, a2Id, b1Id, b2Id, pMf, p1, p2]
    pure (nid, TArr ModeP mf TMultMany a1 b1, TArr ModeP mf TMultMany a2 b2)
emitCoHas sig g (CoAll ModeP mf k co) (CAll dmf wk dc) = do
    (pMf, _) <- emitHasKind sig g mf dmf
    pWk <- emitWfKind sig g k wk
    (pDc, b1, b2) <- emitCoHas sig (EType k : g) co dc
    gId <- emitCtx g
    mfId <- emitTy mf
    kId <- emitKind k
    coId <- emitCo co
    b1Id <- emitTy b1
    b2Id <- emitTy b2
    nid <- emitJudge JCAll [gId, mfId, kId, coId, b1Id, b2Id, pMf, pWk, pDc]
    pure (nid, TAll ModeP mf k b1, TAll ModeP mf k b2)
emitCoHas _ _ co _ = failDag ("unsupported CoHas derivation constructor in LF fragment for: " ++ take 48 (show co))

emitRCoHas :: Sig -> [Entry] -> RCo -> RCoHas sig g rco t1 t2 -> DagM (NodeId, Ty, Ty)
emitRCoHas sig g (RCoRefl t) (RCRefl dk) = do
    (pK, k) <- emitHasKind sig g t dk
    gId <- emitCtx g
    tId <- emitTy t
    kId <- emitKind k
    nid <- emitJudge JRCRefl [gId, tId, kId, pK]
    pure (nid, t, t)
emitRCoHas _ g (RCoVar x) (RCVar p) = do
    (pLk, en) <- emitLookupEntry g x p
    case en of
        ECoerR t1 t2 -> do
            gId <- emitCtx g
            xId <- emitNat x
            t1Id <- emitTy t1
            t2Id <- emitTy t2
            nid <- emitJudge JRCVar [gId, xId, t1Id, t2Id, pLk]
            pure (nid, t1, t2)
        _ -> failDag "internal error: RCVar lookup did not yield ECoerR"
emitRCoHas sig g (RCoSym r) (RCSym dr) = do
    (pDr, t1, t2) <- emitRCoHas sig g r dr
    gId <- emitCtx g
    rId <- emitRCo r
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    nid <- emitJudge JRCSym [gId, rId, t1Id, t2Id, pDr]
    pure (nid, t2, t1)
emitRCoHas sig g (RCoTrans r1 r2) (RCTrans d1 d2) = do
    (p1, t1, t2) <- emitRCoHas sig g r1 d1
    (p2, _, t3) <- emitRCoHas sig g r2 d2
    gId <- emitCtx g
    r1Id <- emitRCo r1
    r2Id <- emitRCo r2
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    t3Id <- emitTy t3
    nid <- emitJudge JRCTrans [gId, r1Id, r2Id, t1Id, t2Id, t3Id, p1, p2]
    pure (nid, t1, t3)
emitRCoHas sig g (RCoSub co) (RCSub dc) = do
    (pDc, t1, t2) <- emitCoHas sig g co dc
    gId <- emitCtx g
    coId <- emitCo co
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    nid <- emitJudge JRCSub [gId, coId, t1Id, t2Id, pDc]
    pure (nid, t1, t2)
emitRCoHas sig g (RCoNew d ts) (RCNew ld ka) = do
    (pSig, decl) <- emitSigLookup sig d ld
    case decl of
        MkNewDecl ks rep -> do
            pKa <- emitKArgs sig g ts ks [] ka
            (pLhs, lhs) <- emitApplyTyArgs (TCon d) ts
            (pRev, rts) <- emitRevAppendTys ts []
            (pTa, env) <- emitTyArgs rts
            (pSub, rhs) <- emitSubstParamsD Zero env rep
            gId <- emitCtx g
            dId <- emitNat d
            tsId <- emitTys ts
            ksId <- emitKinds ks
            repId <- emitTy rep
            lhsId <- emitTy lhs
            rtsId <- emitTys rts
            envId <- emitArgs env
            rhsId <- emitTy rhs
            nid <- emitJudge JRCNew [gId, dId, tsId, ksId, repId, lhsId, rtsId, envId, rhsId, pSig, pKa, pLhs, pRev, pTa, pSub]
            pure (nid, lhs, rhs)
        _ -> failDag "internal error: RCNew declaration is not MkNewDecl"
emitRCoHas sig g (RCoArr ModeP mf (CoRefl TMultMany) r1 r2) (RCArr dmf _ d1 d2) = do
    (pMf, _) <- emitHasKind sig g mf dmf
    (p1, a1, a2) <- emitRCoHas sig g r1 d1
    (p2, b1, b2) <- emitRCoHas sig g r2 d2
    gId <- emitCtx g
    mfId <- emitTy mf
    r1Id <- emitRCo r1
    r2Id <- emitRCo r2
    a1Id <- emitTy a1
    a2Id <- emitTy a2
    b1Id <- emitTy b1
    b2Id <- emitTy b2
    nid <- emitJudge JRCArr [gId, mfId, r1Id, r2Id, a1Id, a2Id, b1Id, b2Id, pMf, p1, p2]
    pure (nid, TArr ModeP mf TMultMany a1 b1, TArr ModeP mf TMultMany a2 b2)
emitRCoHas sig g (RCoAll ModeP mf k r) (RCAll dmf wk dr) = do
    (pMf, _) <- emitHasKind sig g mf dmf
    pWk <- emitWfKind sig g k wk
    (pDr, b1, b2) <- emitRCoHas sig (EType k : g) r dr
    gId <- emitCtx g
    mfId <- emitTy mf
    kId <- emitKind k
    rId <- emitRCo r
    b1Id <- emitTy b1
    b2Id <- emitTy b2
    nid <- emitJudge JRCAll [gId, mfId, kId, rId, b1Id, b2Id, pMf, pWk, pDr]
    pure (nid, TAll ModeP mf k b1, TAll ModeP mf k b2)
emitRCoHas _ _ rco _ = failDag ("unsupported RCoHas derivation constructor in LF fragment for: " ++ take 48 (show rco))

emitSlotsOk :: Sig -> [Entry] -> [Slot] -> [Ty] -> [RArg] -> [Expr] -> [Arg] -> SlotsOk sig g slots xs kos es env -> DagM NodeId
emitSlotsOk _ g [] [] [] [] env SlotsNil = do
    gId <- emitCtx g
    envId <- emitArgs env
    emitJudge JSlotsNil [gId, envId]
emitSlotsOk sig g (SEx k : slots) (x : xs) kos es env (SlotsEx dx rest) = do
    (pSub, k') <- emitSubstParamsKindD Zero env k
    (pDx, _) <- emitHasKind sig g x dx
    pRest <- emitSlotsOk sig g slots xs kos es (ArgTy x : env) rest
    gId <- emitCtx g
    kId <- emitKind k
    slotsId <- emitSlots slots
    xId <- emitTy x
    xsId <- emitTys xs
    kosId <- emitRArgs kos
    esId <- emitExprs es
    envId <- emitArgs env
    k'Id <- emitKind k'
    emitJudge JSlotsEx [gId, kId, slotsId, xId, xsId, kosId, esId, envId, k'Id, pSub, pDx, pRest]
emitSlotsOk sig g (SEq (MkEqn l rt) : slots) xs (RANom ko : kos) es env (SlotsEq dko rest) = do
    (pl, l') <- emitSubstParamsD Zero env l
    (prt, rt') <- emitSubstParamsD Zero env rt
    (pDko, _, _) <- emitCoHas sig g ko dko
    pRest <- emitSlotsOk sig g slots xs kos es (ArgCo ko : env) rest
    gId <- emitCtx g
    lId <- emitTy l
    rtId <- emitTy rt
    slotsId <- emitSlots slots
    xsId <- emitTys xs
    koId <- emitCo ko
    kosId <- emitRArgs kos
    esId <- emitExprs es
    envId <- emitArgs env
    l'Id <- emitTy l'
    rt'Id <- emitTy rt'
    emitJudge JSlotsEq [gId, lId, rtId, slotsId, xsId, koId, kosId, esId, envId, l'Id, rt'Id, pl, prt, pDko, pRest]
emitSlotsOk sig g (SEqR (MkEqn l rt) : slots) xs (RARep ko : kos) es env (SlotsEqR dko rest) = do
    (pl, l') <- emitSubstParamsD Zero env l
    (prt, rt') <- emitSubstParamsD Zero env rt
    (pDko, _, _) <- emitRCoHas sig g ko dko
    pRest <- emitSlotsOk sig g slots xs kos es env rest
    gId <- emitCtx g
    lId <- emitTy l
    rtId <- emitTy rt
    slotsId <- emitSlots slots
    xsId <- emitTys xs
    koId <- emitRCo ko
    kosId <- emitRArgs kos
    esId <- emitExprs es
    envId <- emitArgs env
    l'Id <- emitTy l'
    rt'Id <- emitTy rt'
    emitJudge JSlotsEqR [gId, lId, rtId, slotsId, xsId, koId, kosId, esId, envId, l'Id, rt'Id, pl, prt, pDko, pRest]
emitSlotsOk sig g (SField mp f : slots) xs kos (e : es) env (SlotsField de rest)
    | Just b <- fieldMultToBool mp = do
        (pf, f') <- emitSubstParamsD Zero env f
        (pDe, _) <- emitHasType sig g e de
        (pRef, re) <- emitReflect e
        pRest <- emitSlotsOk sig g slots xs kos es (ArgTy re : env) rest
        mId <- emitBool b
        gId <- emitCtx g
        fId <- emitTy f
        slotsId <- emitSlots slots
        xsId <- emitTys xs
        kosId <- emitRArgs kos
        eId <- emitExpr e
        esId <- emitExprs es
        envId <- emitArgs env
        f'Id <- emitTy f'
        reId <- emitTy re
        emitJudge JSlotsField [mId, gId, fId, slotsId, xsId, kosId, eId, esId, envId, f'Id, reId, pf, pDe, pRef, pRest]
emitSlotsOk _ _ (SField _ _ : _) _ _ _ _ (SlotsField _ _) = failDag "unsupported SField multiplicity in emitSlotsOk"
emitSlotsOk _ _ _ _ _ _ _ (SlotsPrim _ _) = failDag "unsupported SlotsOk SlotsPrim in LF fragment"
emitSlotsOk _ _ _ _ _ _ _ _ = failDag "internal error: mismatched SlotsOk"

multProdIsMany :: MultProd p q r -> Bool
multProdIsMany MPManyL = True
multProdIsMany MPManyR = True
multProdIsMany _ = False

slotMultsAllMany :: SlotMultsOk q slots env pis -> Bool
slotMultsAllMany SlotMultsNil = True
slotMultsAllMany (SlotMultsEx rest) = slotMultsAllMany rest
slotMultsAllMany (SlotMultsEq rest) = slotMultsAllMany rest
slotMultsAllMany (SlotMultsEqR rest) = slotMultsAllMany rest
slotMultsAllMany (SlotMultsPrim rest) = slotMultsAllMany rest
slotMultsAllMany (SlotMultsSizeOrd rest) = slotMultsAllMany rest
slotMultsAllMany (SlotMultsField mp rest) = multProdIsMany mp && slotMultsAllMany rest

fieldMultsAllMany :: FieldMultsOk q mpis env pis -> Bool
fieldMultsAllMany FieldMultsNil = True
fieldMultsAllMany (FieldMultsCons mp rest) = multProdIsMany mp && fieldMultsAllMany rest

emitAltsOk :: Sig -> [Entry] -> [Expr] -> [Con] -> [Ty] -> Ty -> AltsOk sig g q alts cs ts r -> DagM NodeId
emitAltsOk _ g [] [] ts r AltsNil = do
    gId <- emitCtx g
    tsId <- emitTys ts
    rId <- emitTy r
    emitJudge JAltsNil [gId, tsId, rId]
emitAltsOk sig g (alt : alts) (MkCon slots : cs) ts r (AltsCons smOk dalt rest) = do
    when (not (slotMultsAllMany smOk)) (failDag "unsupported non-Many case alternative multiplicity in LF fragment")
    (pRev, rts) <- emitRevAppendTys ts []
    (pTa, env) <- emitTyArgs rts
    (pGalt, altT) <- emitGaltTy slots env r
    (pAlt, _) <- emitHasType sig g alt dalt
    pRest <- emitAltsOk sig g alts cs ts r rest
    gId <- emitCtx g
    altId <- emitExpr alt
    altsId <- emitExprs alts
    slotsId <- emitSlots slots
    csId <- emitCons cs
    tsId <- emitTys ts
    rId <- emitTy r
    rtsId <- emitTys rts
    envId <- emitArgs env
    altTId <- emitTy altT
    emitJudge JAltsCons [gId, altId, altsId, slotsId, csId, tsId, rId, rtsId, envId, altTId, pRev, pTa, pGalt, pAlt, pRest]
emitAltsOk _ _ _ _ _ _ _ = failDag "internal error: mismatched AltsOk"

emitAltsROk :: Sig -> [Entry] -> [Expr] -> [Con] -> [Ty] -> Ty -> Nat -> Nat -> Ty -> AltsROk sig g q alts cs ts i d j r -> DagM NodeId
emitAltsROk _ g [] [] ts i d j r AltsRNil = do
    gId <- emitCtx g
    tsId <- emitTys ts
    iId <- emitTy i
    dId <- emitNat d
    jId <- emitNat j
    rId <- emitTy r
    emitJudge JAltsRNil [gId, tsId, iId, dId, jId, rId]
emitAltsROk sig g (alt : alts) (MkCon slots : cs) ts i d j r (AltsRCons fo fmOk dalt rest) = do
    when (not (fieldMultsAllMany fmOk)) (failDag "unsupported non-Many retained-case alternative multiplicity in LF fragment")
    (pFo, fs) <- emitFieldsOf slots fo
    (pRev, rts) <- emitRevAppendTys ts []
    (pTa, env) <- emitTyArgs rts
    (pAltT, altT) <- emitAltTy fs env i d j ts r []
    (pAlt, _) <- emitHasType sig g alt dalt
    pRest <- emitAltsROk sig g alts cs ts i d (Succ j) r rest
    gId <- emitCtx g
    altId <- emitExpr alt
    altsId <- emitExprs alts
    slotsId <- emitSlots slots
    csId <- emitCons cs
    tsId <- emitTys ts
    iId <- emitTy i
    dId <- emitNat d
    jId <- emitNat j
    rId <- emitTy r
    fsId <- emitTys fs
    rtsId <- emitTys rts
    envId <- emitArgs env
    altTId <- emitTy altT
    emitJudge JAltsRCons [gId, altId, altsId, slotsId, csId, tsId, iId, dId, jId, rId, fsId, rtsId, envId, altTId, pFo, pRev, pTa, pAltT, pAlt, pRest]
emitAltsROk _ _ _ _ _ _ _ _ _ _ = failDag "internal error: mismatched AltsROk"

emitRuntimeLifted :: Sig -> [Entry] -> Ty -> RuntimeType sig g r -> DagM NodeId
emitRuntimeLifted sig g r (LiftedResult kr) = fst <$> emitHasKind sig g r kr
emitRuntimeLifted _ _ _ (SoloResult _) = failDag "unsupported RuntimeType SoloResult in LF fragment"
emitRuntimeLifted _ _ _ PrimitiveResult = failDag "unsupported RuntimeType PrimitiveResult in LF fragment"

emitHasType :: Sig -> [Entry] -> Expr -> HasType sig g e a -> DagM (NodeId, Ty)
emitHasType _ g (EVar x) (TyVar p) = do
    (pLk, en) <- emitLookupEntry g x p
    case en of
        ETerm a -> do
            gId <- emitCtx g
            xId <- emitNat x
            aId <- emitTy a
            nid <- emitJudge JTyVar [gId, xId, aId, pLk]
            pure (nid, a)
        _ -> failDag "internal error: TyVar lookup did not yield ETerm"
emitHasType _ g (EVar x) (TyVarR p) = do
    (pLk, en) <- emitLookupEntry g x p
    case en of
        ERet a -> do
            gId <- emitCtx g
            xId <- emitNat x
            aId <- emitTy a
            nid <- emitJudge JTyVarR [gId, xId, aId, pLk]
            pure (nid, a)
        _ -> failDag "internal error: TyVarR lookup did not yield ERet"
emitHasType _ g (EVar x) (TyVarTR p) = do
    (pLk, en) <- emitLookupEntry g x p
    case en of
        ETypeR a -> do
            gId <- emitCtx g
            xId <- emitNat x
            aId <- emitTy a
            nid <- emitJudge JTyVarTR [gId, xId, aId, pLk]
            pure (nid, a)
        _ -> failDag "internal error: TyVarTR lookup did not yield ETypeR"
emitHasType _ g (EMatch m) TyMatch = do
    gId <- emitCtx g
    mId <- emitMatchFlag m
    nid <- emitJudge JTyMatch [gId, mId]
    pure (nid, TMatchability)
emitHasType sig g (ELam ModeP TMultMany a e) (TyLam _ da de _) = do
    (pDa, _) <- emitHasKind sig g a da
    (pDe, b) <- emitHasType sig (ETerm a : g) e de
    (pFr, isFr) <- emitFreshFlagTy Zero b
    when (not isFr) (failDag "internal error: TyLam body type failed FreshFlagTy")
    (pSub, b') <- emitSubstTy Zero lowerReplVal b
    gId <- emitCtx g
    aId <- emitTy a
    eId <- emitExpr e
    bId <- emitTy b
    b'Id <- emitTy b'
    nid <- emitJudge JTyLam [gId, aId, eId, bId, b'Id, pDa, pDe, pFr, pSub]
    pure (nid, TArr ModeP unmatchableTy TMultMany a b')
emitHasType sig g (ELamR ModeP vis TMultMany a e) (TyLamR _ da db de) = do
    (pDa, _) <- emitHasKind sig g a da
    (pDe, b) <- emitHasType sig (ERet a : g) e de
    (pDb, _) <- emitHasKind sig (ERet a : g) b db
    (pMk, res) <- emitMkRetFun vis a b
    gId <- emitCtx g
    visId <- emitRetVis vis
    aId <- emitTy a
    eId <- emitExpr e
    bId <- emitTy b
    resId <- emitTy res
    nid <- emitJudge JTyLamR [gId, visId, aId, eId, bId, resId, pDa, pDb, pDe, pMk]
    pure (nid, res)
emitHasType sig g (EApp f e) (TyApp df de) = do
    (pDf, tf) <- emitHasType sig g f df
    case tf of
        TArr ModeP mf TMultMany a b -> do
            (pDe, _) <- emitHasType sig g e de
            gId <- emitCtx g
            fId <- emitExpr f
            eId <- emitExpr e
            mfId <- emitTy mf
            aId <- emitTy a
            bId <- emitTy b
            nid <- emitJudge JTyApp [gId, fId, eId, mfId, aId, bId, pDf, pDe]
            pure (nid, b)
        TArr _ _ _ _ _ -> failDag "unsupported non-Many TArr in TyApp for LF fragment"
        _ -> failDag "internal error: TyApp function did not yield TArr"
emitHasType sig g (EApp f e) (TyAppR df de) = do
    (pDf, tf) <- emitHasType sig g f df
    case tf of
        TPi ModeP vis TMultMany a b -> do
            (pDe, _) <- emitHasType sig g e de
            (pRef, re) <- emitReflect e
            let repl = Repl re (RANom (CoRefl unitBody)) e
            (pSub, res) <- emitSubstTy Zero repl b
            gId <- emitCtx g
            fId <- emitExpr f
            eId <- emitExpr e
            visId <- emitRetVis vis
            aId <- emitTy a
            bId <- emitTy b
            reId <- emitTy re
            resId <- emitTy res
            nid <- emitJudge JTyAppR [gId, fId, eId, visId, aId, bId, reId, resId, pDf, pDe, pRef, pSub]
            pure (nid, res)
        TPi _ _ _ _ _ -> failDag "unsupported non-Many TPi in TyAppR for LF fragment"
        _ -> failDag "internal error: TyAppR function did not yield TPi"
emitHasType sig g (ETLam ModeP k e) (TyTLam wk db de) = do
    pWk <- emitWfKind sig g k wk
    (pDe, b) <- emitHasType sig (EType k : g) e de
    (pDb, _) <- emitHasKind sig (EType k : g) b db
    gId <- emitCtx g
    kId <- emitKind k
    eId <- emitExpr e
    bId <- emitTy b
    nid <- emitJudge JTyTLam [gId, kId, eId, bId, pWk, pDb, pDe]
    pure (nid, TAll ModeP unmatchableTy k b)
emitHasType sig g (ETApp e t) (TyTApp de dt) = do
    (pDe, te) <- emitHasType sig g e de
    case te of
        TAll ModeP mf k b -> do
            (pDt, _) <- emitHasKind sig g t dt
            (pUn, ut) <- emitUnreflect t
            (pRef, rt) <- emitReflect ut
            let repl = Repl rt (RANom (CoRefl unitBody)) ut
            (pSub, res) <- emitSubstTy Zero repl b
            gId <- emitCtx g
            eId <- emitExpr e
            tId <- emitTy t
            mfId <- emitTy mf
            kId <- emitKind k
            bId <- emitTy b
            utId <- emitExpr ut
            rtId <- emitTy rt
            resId <- emitTy res
            nid <- emitJudge JTyTApp [gId, eId, tId, mfId, kId, bId, utId, rtId, resId, pDe, pDt, pUn, pRef, pSub]
            pure (nid, res)
        _ -> failDag "internal error: TyTApp head did not yield TAll"
emitHasType sig g (ECoLam t1 t2 e) (TyCoLam d1 d2 db de) = do
    (p1, k1) <- emitHasKind sig g t1 d1
    (p2, k2) <- emitHasKind sig g t2 d2
    (pDe, b) <- emitHasType sig (ECoer t1 t2 : g) e de
    (pDb, _) <- emitHasKind sig (ECoer t1 t2 : g) b db
    gId <- emitCtx g
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    eId <- emitExpr e
    bId <- emitTy b
    k1Id <- emitKind k1
    k2Id <- emitKind k2
    nid <- emitJudge JTyCoLam [gId, t1Id, t2Id, eId, bId, k1Id, k2Id, p1, p2, pDb, pDe]
    pure (nid, TCoArr t1 t2 b)
emitHasType sig g (ECoLamR t1 t2 e) (TyCoLamR d1 d2 db de) = do
    (p1, _) <- emitHasKind sig g t1 d1
    (p2, _) <- emitHasKind sig g t2 d2
    (pDe, b) <- emitHasType sig (ECoerR t1 t2 : g) e de
    (pDb, _) <- emitHasKind sig (ECoerR t1 t2 : g) b db
    gId <- emitCtx g
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    eId <- emitExpr e
    bId <- emitTy b
    nid <- emitJudge JTyCoLamR [gId, t1Id, t2Id, eId, bId, p1, p2, pDb, pDe]
    pure (nid, TCoArrR t1 t2 b)
emitHasType sig g (ECoApp f co) (TyCoApp df dc) = do
    (pDf, tf) <- emitHasType sig g f df
    case tf of
        TCoArr t1 t2 b -> do
            (pDc, _, _) <- emitCoHas sig g co dc
            let repl = Repl unitBody (RANom co) (ETy unitBody)
            (pSub, res) <- emitSubstTy Zero repl b
            gId <- emitCtx g
            fId <- emitExpr f
            coId <- emitCo co
            t1Id <- emitTy t1
            t2Id <- emitTy t2
            bId <- emitTy b
            resId <- emitTy res
            nid <- emitJudge JTyCoApp [gId, fId, coId, t1Id, t2Id, bId, resId, pDf, pDc, pSub]
            pure (nid, res)
        _ -> failDag "internal error: TyCoApp head did not yield TCoArr"
emitHasType sig g (ECoAppR f rco) (TyCoAppR df dc) = do
    (pDf, tf) <- emitHasType sig g f df
    case tf of
        TCoArrR t1 t2 b -> do
            (pDc, _, _) <- emitRCoHas sig g rco dc
            let repl = Repl unitBody (RARep rco) (ETy unitBody)
            (pSub, res) <- emitSubstTy Zero repl b
            gId <- emitCtx g
            fId <- emitExpr f
            rcoId <- emitRCo rco
            t1Id <- emitTy t1
            t2Id <- emitTy t2
            bId <- emitTy b
            resId <- emitTy res
            nid <- emitJudge JTyCoAppR [gId, fId, rcoId, t1Id, t2Id, bId, resId, pDf, pDc, pSub]
            pure (nid, res)
        _ -> failDag "internal error: TyCoAppR head did not yield TCoArrR"
emitHasType sig g (ECast e co) (TyCast de dc dk2) = do
    (pDe, t1) <- emitHasType sig g e de
    (pDc, _, t2) <- emitCoHas sig g co dc
    (pK2, _) <- emitHasKind sig g t2 dk2
    gId <- emitCtx g
    eId <- emitExpr e
    coId <- emitCo co
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    nid <- emitJudge JTyCast [gId, eId, coId, t1Id, t2Id, pDe, pDc, pK2]
    pure (nid, t2)
emitHasType sig g (ECastR e rco) (TyCastR de dc dk2) = do
    (pDe, t1) <- emitHasType sig g e de
    (pDc, _, t2) <- emitRCoHas sig g rco dc
    (pK2, _) <- emitHasKind sig g t2 dk2
    gId <- emitCtx g
    eId <- emitExpr e
    rcoId <- emitRCo rco
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    nid <- emitJudge JTyCastR [gId, eId, rcoId, t1Id, t2Id, pDe, pDc, pK2]
    pure (nid, t2)
emitHasType sig g (ECon d i ts ord xs kos es) (TyCon (LookupAlg ld AlgInd) lc ka so) = do
    (pSig, decl) <- emitSigLookup sig d ld
    case decl of
        MkDecl ks cs -> do
            (pLc, con) <- emitLookupCon cs i lc
            case con of
                MkCon slots -> do
                    pKa <- emitKArgs sig g ts ks [] ka
                    (pRev, rts) <- emitRevAppendTys ts []
                    (pTa, env) <- emitTyArgs rts
                    pSo <- emitSlotsOk sig g slots xs kos es env so
                    (pOrd, _) <- emitSlotOrder slots
                    (pApp, res) <- emitApplyTyArgs (TCon d) ts
                    gId <- emitCtx g
                    dId <- emitNat d
                    iId <- emitNat i
                    tsId <- emitTys ts
                    ordId <- emitSlotTags ord
                    xsId <- emitTys xs
                    kosId <- emitRArgs kos
                    esId <- emitExprs es
                    ksId <- emitKinds ks
                    csId <- emitCons cs
                    slotsId <- emitSlots slots
                    rtsId <- emitTys rts
                    envId <- emitArgs env
                    resId <- emitTy res
                    nid <- emitJudge JTyCon [gId, dId, iId, tsId, ordId, xsId, kosId, esId, ksId, csId, slotsId, rtsId, envId, resId, pSig, pLc, pKa, pRev, pTa, pSo, pOrd, pApp]
                    pure (nid, res)
        _ -> failDag "internal error: TyCon declaration is not MkDecl"
emitHasType sig g (ECaseMatch e r m u) (TyCaseMatch de rt dm du) = do
    (pDe, _) <- emitHasType sig g e de
    pKr <- emitRuntimeLifted sig g r rt
    (pDm, _) <- emitHasType sig g m dm
    (pDu, _) <- emitHasType sig g u du
    gId <- emitCtx g
    eId <- emitExpr e
    rId <- emitTy r
    mId <- emitExpr m
    uId <- emitExpr u
    nid <- emitJudge JTyCaseMatch [gId, eId, rId, mId, uId, pDe, pKr, pDm, pDu]
    pure (nid, r)
emitHasType sig g (ECase TMultMany e r alts) (TyCase _ de (LookupAlg ld AlgInd) ka rt altsOk) = do
    (pDe, scrutTy) <- emitHasType sig g e de
    case tConSpine scrutTy of
        IsConSpine d ts -> do
            (pApp, _) <- emitApplyTyArgs (TCon d) ts
            (pSig, decl) <- emitSigLookup sig d ld
            case decl of
                MkDecl ks cs -> do
                    pKa <- emitKArgs sig g ts ks [] ka
                    pKr <- emitRuntimeLifted sig g r rt
                    pAlts <- emitAltsOk sig g alts cs ts r altsOk
                    gId <- emitCtx g
                    eId <- emitExpr e
                    rId <- emitTy r
                    altsId <- emitExprs alts
                    dId <- emitNat d
                    tsId <- emitTys ts
                    ksId <- emitKinds ks
                    csId <- emitCons cs
                    scrutId <- emitTy scrutTy
                    nid <- emitJudge JTyCase [gId, eId, rId, altsId, dId, tsId, ksId, csId, scrutId, pApp, pDe, pSig, pKa, pKr, pAlts]
                    pure (nid, r)
                _ -> failDag "internal error: TyCase declaration is not MkDecl"
        NoConSpine -> failDag "internal error: TyCase scrutinee type is not a TCon spine"
        IsCastSpine -> failDag "unsupported TyCase cast scrutinee spine in LF fragment"
emitHasType sig g (ECaseR TMultMany i e co r alts) (TyCaseR _ de di dc (LookupAlg ld AlgInd) ka kr altsROk) = do
    (pDe, scrutTy) <- emitHasType sig g e de
    case tConSpine scrutTy of
        IsConSpine d ts -> do
            (pApp, _) <- emitApplyTyArgs (TCon d) ts
            (pDi, _) <- emitHasKind sig g i di
            (pRef, re) <- emitReflect e
            (pDc, _, _) <- emitCoHas sig g co dc
            (pSig, decl) <- emitSigLookup sig d ld
            case decl of
                MkDecl ks cs -> do
                    pKa <- emitKArgs sig g ts ks [] ka
                    (pKr, _) <- emitHasKind sig g r kr
                    pAlts <- emitAltsROk sig g alts cs ts i d Zero r altsROk
                    gId <- emitCtx g
                    iId <- emitTy i
                    eId <- emitExpr e
                    coId <- emitCo co
                    rId <- emitTy r
                    altsId <- emitExprs alts
                    dId <- emitNat d
                    tsId <- emitTys ts
                    ksId <- emitKinds ks
                    csId <- emitCons cs
                    scrutId <- emitTy scrutTy
                    reId <- emitTy re
                    nid <- emitJudge JTyCaseR [gId, iId, eId, coId, rId, altsId, dId, tsId, ksId, csId, scrutId, reId, pApp, pDe, pDi, pRef, pDc, pSig, pKa, pKr, pAlts]
                    pure (nid, r)
                _ -> failDag "internal error: TyCaseR declaration is not MkDecl"
        NoConSpine -> failDag "internal error: TyCaseR scrutinee type is not a TCon spine"
        IsCastSpine -> failDag "unsupported TyCaseR cast scrutinee spine in LF fragment"
emitHasType sig g (ELet TMultMany a e b) (TyLet _ da de db _ _) = do
    (pDa, _) <- emitHasKind sig g a da
    (pDe, _) <- emitHasType sig g e de
    (pDb, r) <- emitHasType sig (ETerm a : g) b db
    (pFr, isFr) <- emitFreshFlagTy Zero r
    when (not isFr) (failDag "internal error: TyLet result type failed FreshFlagTy")
    (pSub, r') <- emitSubstTy Zero lowerReplVal r
    gId <- emitCtx g
    aId <- emitTy a
    eId <- emitExpr e
    bId <- emitExpr b
    rId <- emitTy r
    r'Id <- emitTy r'
    nid <- emitJudge JTyLet [gId, aId, eId, bId, rId, r'Id, pDa, pDe, pDb, pFr, pSub]
    pure (nid, r')
emitHasType sig g (EFix a e) (TyFix da de) = do
    (pDa, _) <- emitHasKind sig g a da
    (pSh, sa) <- emitShiftTy Zero a
    (pDe, _) <- emitHasType sig (ETerm a : g) e de
    gId <- emitCtx g
    aId <- emitTy a
    eId <- emitExpr e
    saId <- emitTy sa
    nid <- emitJudge JTyFix [gId, aId, eId, saId, pDa, pSh, pDe]
    pure (nid, a)
emitHasType sig g (EAbsurd r co) (TyAbsurd dc ap kr) = do
    (pDc, t1, t2) <- emitCoHas sig g co dc
    pAp <- emitApart t1 t2 ap
    (pKr, _) <- emitHasKind sig g r kr
    gId <- emitCtx g
    rId <- emitTy r
    coId <- emitCo co
    t1Id <- emitTy t1
    t2Id <- emitTy t2
    nid <- emitJudge JTyAbsurd [gId, rId, coId, t1Id, t2Id, pDc, pAp, pKr]
    pure (nid, r)
emitHasType _ _ e _ = failDag ("unsupported HasType derivation constructor in LF fragment for: " ++ take 48 (show e))

-- ---------------------------------------------------------------------------
-- Top-level derivation export wrappers
-- ---------------------------------------------------------------------------

-- | Export a verified 'HasType' derivation into a hash-consed flat 'LFDag'.
exportHasTypeToLFDag ::
    Sig ->
    [Entry] ->
    Expr ->
    HasType sig g e a ->
    Either String LFDag
exportHasTypeToLFDag sig g e ht = runDagM (fst <$> emitHasType sig g e ht)

-- | Export a verified 'HasKind' derivation into a hash-consed flat 'LFDag'.
exportHasKindToLFDag ::
    Sig ->
    [Entry] ->
    Ty ->
    HasKind sig g t k ->
    Either String LFDag
exportHasKindToLFDag sig g t hk = runDagM (fst <$> emitHasKind sig g t hk)

-- | Export a verified 'CoHas' derivation into a hash-consed flat 'LFDag'.
exportCoHasToLFDag ::
    Sig ->
    [Entry] ->
    Co ->
    CoHas sig g co t1 t2 ->
    Either String LFDag
exportCoHasToLFDag sig g co hc = runDagM ((\(nid, _, _) -> nid) <$> emitCoHas sig g co hc)

-- | Export a verified 'RCoHas' derivation into a hash-consed flat 'LFDag'.
exportRCoHasToLFDag ::
    Sig ->
    [Entry] ->
    RCo ->
    RCoHas sig g rco t1 t2 ->
    Either String LFDag
exportRCoHasToLFDag sig g rco hr = runDagM ((\(nid, _, _) -> nid) <$> emitRCoHas sig g rco hr)

-- ---------------------------------------------------------------------------
-- EFix detection, report formatting, and live .ohs export + reflection
-- ---------------------------------------------------------------------------

-- | Check whether a closed 'Expr' uses general recursion ('EFix').
exprContainsEFix :: Expr -> Bool
exprContainsEFix = \case
    EFix _ _ -> True
    EVar _ -> False
    EMatch _ -> False
    EMultOne -> False
    EMultMany -> False
    EMultMul a b -> exprContainsEFix a || exprContainsEFix b
    ESize0 -> False
    ESizeUp e -> exprContainsEFix e
    ESizeMax a b -> exprContainsEFix a || exprContainsEFix b
    ESizeFin e -> exprContainsEFix e
    ESizeInfty -> False
    ESizeOrdLam _ e -> exprContainsEFix e
    ESizeSubLam _ _ e -> exprContainsEFix e
    ESizeOrdApp e _ -> exprContainsEFix e
    ESizeSubApp e _ -> exprContainsEFix e
    EDelay _ _ _ e -> exprContainsEFix e
    EForce _ _ e -> exprContainsEFix e
    ECoerceSize e _ -> exprContainsEFix e
    ELit _ -> False
    ETy _ -> False
    EAbsurd _ _ -> False
    ELam _ _ _ e -> exprContainsEFix e
    ELamR _ _ _ _ e -> exprContainsEFix e
    EApp f a -> exprContainsEFix f || exprContainsEFix a
    ETLam _ _ e -> exprContainsEFix e
    ETApp e _ -> exprContainsEFix e
    ECoLam _ _ e -> exprContainsEFix e
    ECoLamR _ _ e -> exprContainsEFix e
    ECoApp e _ -> exprContainsEFix e
    ECoAppR e _ -> exprContainsEFix e
    ECast e _ -> exprContainsEFix e
    ECastR e _ -> exprContainsEFix e
    ESubMult e _ -> exprContainsEFix e
    ECon _ _ _ _ _ _ es -> any exprContainsEFix es
    ECaseMatch e _ m u -> exprContainsEFix e || exprContainsEFix m || exprContainsEFix u
    EIntAdd _ a b -> exprContainsEFix a || exprContainsEFix b
    ESolo field -> exprContainsEFix field
    ECaseSolo p arm -> exprContainsEFix p || exprContainsEFix arm
    ECaseLit e _ _ arms def -> exprContainsEFix e || any exprContainsEFix arms || exprContainsEFix def
    ECase _ e _ alts -> exprContainsEFix e || any exprContainsEFix alts
    ECaseR _ _ e _ _ alts -> exprContainsEFix e || any exprContainsEFix alts
    ELet _ _ e b -> exprContainsEFix e || exprContainsEFix b
    EPack _ _ e -> exprContainsEFix e
    EUnpack _ _ p _ body -> exprContainsEFix p || exprContainsEFix body
    EPrivateField _ orig cur -> exprContainsEFix orig || exprContainsEFix cur
    EObservedCase _ orig cur _ arms -> exprContainsEFix orig || exprContainsEFix cur || any exprContainsEFix arms
    EObservedField _ cur term -> exprContainsEFix cur || exprContainsEFix term
    EUnpackNested _ pkg _ arms -> exprContainsEFix pkg || any exprContainsEFix arms
    EUnpackCase _ pkg _ arms -> exprContainsEFix pkg || any exprContainsEFix arms
    EUnpackPack _ _ _ payload body -> exprContainsEFix payload || exprContainsEFix body

-- | Label whether a closed Dependent Core expression uses 'EFix'.
axiomsTagForExpr :: Expr -> String
axiomsTagForExpr e =
    if exprContainsEFix e
        then "programmatic (EFix)"
        else "logical (EFix-free)"

-- | Verified flat DAG LF certificate report returned by 'exportAndVerifyOhsEntry'.
data LFDagReport = LFDagReport
    { ldrEntryName :: !String
    , ldrAxiomsTag :: !String
    , ldrClosedExpr :: !Expr
    , ldrClosedTy :: !Ty
    , ldrDag :: !LFDag
    , ldrBitsStr :: !String
    , ldrDagNodes :: !Int
    , ldrDagBits :: !Int
    , ldrDagBytes :: !Int
    , ldrRoundTripOk :: !Bool
    , ldrCheckOk :: !Bool
    , ldrReflectedDerivSize :: !Int
    }

data ReplayScope (sig :: Sig) where
    ReplayScope ::
        forall (sig :: Sig) (n :: Nat).
        Is n ->
        foreach (g :: IC.Context n) ->
        WfCtx sig (IC.forgetContext g) ->
        CheckedDefs Complete sig (IC.forgetContext g) ->
        ReplayScope sig

revealBool :: foreach (b :: Bool) -> Inspect b
revealBool b = Reveal b Refl

{- | Replay an assumption-free 'CheckedEnv' up to @targetName@, close its
typing derivation into @HasType sig [] closedE closedTy@, export the
hash-consed 'LFDag', verify bijective-base-2 bit round-trip and 'checkLFDag',
and run the machine-checked 'reflectLFDagHasType' theorem to recover and force
a genuine "DHCore.Dep.Typing" 'HasType' derivation.
-}
exportAndVerifyOhsEntry :: CheckedEnv -> String -> Either String LFDagReport
exportAndVerifyOhsEntry env targetName =
    exportAndVerifySig False (checkedEnvEntries env) targetName (checkedEnvSig env)

{- | Replay an assumption-free 'CheckedEnv', run kernel 'superoptClosedCore'
on the closed typing derivation, export the superoptimized Core derivation
to a flat DAG LF certificate, verify 'checkLFDag', and run live
'reflectLFDagHasType' back into "DHCore.Dep.Typing".
-}
exportAndVerifySuperoptOhsEntry :: CheckedEnv -> String -> Either String LFDagReport
exportAndVerifySuperoptOhsEntry env targetName =
    exportAndVerifySig True (checkedEnvEntries env) targetName (checkedEnvSig env)

exportAndVerifySig ::
    Bool ->
    [CheckedEntry] ->
    String ->
    foreach (sig :: Sig) ->
    Either String LFDagReport
exportAndVerifySig useSuperopt entries targetName sig = case wfSig sig of
    Just ws
        | wfSigSize ws > 0 ->
            let cr = checkedRolesOf sig ws
                initScope = ReplayScope (Is Zero) IC.Empty EmptyCtx DefsEmpty
             in walkReplay useSuperopt targetName sig ws cr initScope entries
    _ -> Left "kernel rejected signature during --cert=lf replay"

walkReplay ::
    Bool ->
    String ->
    foreach (sig :: Sig) ->
    WfSig sig ->
    CheckRoles sig ->
    ReplayScope sig ->
    [CheckedEntry] ->
    Either String LFDagReport
walkReplay _ targetName _ _ _ _ [] = Left ("entry not found in verified bindings: " ++ targetName)
walkReplay useSuperopt targetName sig ws cr scope (ce : rest) = case ceStatus ce of
    OhsSkipped -> walkReplay useSuperopt targetName sig ws cr scope rest
    OhsAssumed ->
        Left ("--cert=lf requires an assumption-free .ohs environment, but entry is assumed: " ++ ceName ce)
    OhsVerified -> case ceBody ce of
        Nothing -> Left ("verified binding missing body: " ++ ceName ce)
        Just body -> case scope of
            ReplayScope (Is n) g wg defs -> case (I.elaborateTy n n (ceType ce), I.elaborateE n n body) of
                (Just (I.ImageTy (Is t) Refl), Just (I.ImageE (Is term) Refl)) ->
                    case extendCheckedIn sig cr g wg t term of
                        Just (CheckedExt wg' rt de)
                            | runtimeTypeSize rt > 0 && derivSize de > 0 ->
                                if ceName ce == targetName
                                    then finishReplay useSuperopt targetName sig ws g defs (I.forgetE term) (I.forgetTy t) de
                                    else
                                        let defs' = DefChecked (Is (I.forgetTy t)) (Is (I.forgetE term)) rt de defs
                                            scope' = ReplayScope (Is (Succ n)) (IC.Extend (IC.TermVar t) g) wg' defs'
                                         in walkReplay useSuperopt targetName sig ws cr scope' rest
                        _ -> Left ("--cert=lf kernel check failed on binding: " ++ ceName ce)
                _ -> Left ("--cert=lf scope check failed on binding: " ++ ceName ce)
    OhsTransparent -> case ceBody ce of
        Nothing -> Left ("transparent binding missing body: " ++ ceName ce)
        Just body -> case scope of
            ReplayScope (Is n) g wg defs -> case (I.elaborateTy n n (ceType ce), I.elaborateE n n body) of
                (Just (I.ImageTy (Is t) Refl), Just (I.ImageE (Is term) Refl)) ->
                    case extendTransparentIn sig cr g wg t term of
                        Just (TransparentExt (Is g2) eqCtx wg2 rt de) ->
                            if runtimeTypeSize rt > 0 && derivSize de > 0
                                then
                                    if ceName ce == targetName
                                        then finishReplay useSuperopt targetName sig ws g defs (I.forgetE term) (I.forgetTy t) de
                                        else case eqCtx of
                                            Refl ->
                                                let defs' = DefTransparent (Is (I.forgetTy t)) (Is (I.forgetE term)) rt de defs
                                                    scope' = ReplayScope (Is (Succ (Succ n))) g2 wg2 defs'
                                                 in walkReplay useSuperopt targetName sig ws cr scope' rest
                                else Left ("--cert=lf kernel check failed on transparent binding: " ++ ceName ce)
                        Nothing -> Left ("--cert=lf kernel check failed on transparent binding: " ++ ceName ce)
                _ -> Left ("--cert=lf scope check failed on transparent binding: " ++ ceName ce)

finishReplay ::
    forall (n :: Nat).
    Bool ->
    String ->
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (g :: IC.Context n) ->
    CheckedDefs Complete sig (IC.forgetContext g) ->
    foreach (body :: Expr) (ty :: Ty) ->
    HasType sig (IC.forgetContext g) body ty ->
    Either String LFDagReport
finishReplay useSuperopt targetName sig ws g defs body ty de =
    case closeCheckedDefs sig (IC.forgetContext g) defs body ty de of
        ClosedTerm (Is closedE) (Is closedTy) closedDe ->
            if useSuperopt
                then case superoptClosedCore sig ws Zero closedE closedDe of
                    MkSuperoptCore optE optDe ->
                        case exportHasTypeToLFDag sig [] optE optDe of
                            Right dag -> verifyAndReflectClosed targetName sig optE closedTy dag
                            Left _ -> case superoptClosedCoreLF sig ws Zero closedE closedDe of
                                MkSuperoptCore lfOptE lfOptDe -> do
                                    dag <- exportHasTypeToLFDag sig [] lfOptE lfOptDe
                                    verifyAndReflectClosed targetName sig lfOptE closedTy dag
                else do
                    dag <- exportHasTypeToLFDag sig [] closedE closedDe
                    verifyAndReflectClosed targetName sig closedE closedTy dag

verifyAndReflectClosed ::
    String ->
    foreach (sig :: Sig) (closedE :: Expr) (closedTy :: Ty) (dag :: LFDag) ->
    Either String LFDagReport
verifyAndReflectClosed targetName sig closedE closedTy dag =
    let bits = encodeLFDagBits dag
        bitsStr = bitsToString bits
        rtOk = decodeLFDagBits bits == Just dag
        j = CJHasType [] closedE closedTy
     in if not rtOk
            then Left ("LFDag bijective-base-2 bit round-trip failed for " ++ targetName)
            else case revealBool (checkLFDag (coreSig sig) dag (encodeJudgment j)) of
                Reveal False _ ->
                    Left
                        ( "checkLFDag returned False on exported DAG for "
                            ++ targetName
                            ++ " ("
                            ++ diagnoseDagFailure (coreSig sig) dag
                            ++ ")"
                        )
                Reveal True eq ->
                    let reflectedHt = reflectLFDagHasType sig dag [] closedE closedTy eq
                        !dSize = derivSize reflectedHt
                     in if dSize <= 0
                            then Left ("reflectLFDagHasType returned zero derivSize for " ++ targetName)
                            else
                                Right
                                    LFDagReport
                                        { ldrEntryName = targetName
                                        , ldrAxiomsTag = axiomsTagForExpr closedE
                                        , ldrClosedExpr = closedE
                                        , ldrClosedTy = closedTy
                                        , ldrDag = dag
                                        , ldrBitsStr = bitsStr
                                        , ldrDagNodes = length dag
                                        , ldrDagBits = length bitsStr
                                        , ldrDagBytes = (length bitsStr + 7) `div` 8
                                        , ldrRoundTripOk = rtOk
                                        , ldrCheckOk = True
                                        , ldrReflectedDerivSize = dSize
                                        }

-- | Format a structured human-readable report comparing flat DAG LF against execution bitstreams.
formatLFDagReport :: LFDagReport -> Maybe Int -> Maybe Int -> Maybe Int -> String
formatLFDagReport rep mOhsBytes mBlcOptBits mIotaBits =
    unlines
        ( [ "cert-mode: lf (flat DAG Edinburgh LF certificate, checked by checkLFDag + reflected by reflectLFDagHasType)"
          , "entry:     " ++ ldrEntryName rep
          , "axioms:    " ++ ldrAxiomsTag rep
          , "dag-nodes: " ++ show (ldrDagNodes rep)
          , "dag-bits:  " ++ show (ldrDagBits rep) ++ " bits (" ++ show (ldrDagBytes rep) ++ " bytes, bijective-base-2)"
          , "roundtrip: " ++ show (ldrRoundTripOk rep)
          , "checkLFDag: " ++ show (ldrCheckOk rep)
          , "reflected: OK (HasType derivSize=" ++ show (ldrReflectedDerivSize rep) ++ ")"
          ]
            ++ maybe [] (\b -> ["ohs-size:  " ++ show b ++ " bytes"]) mOhsBytes
            ++ maybe [] (\n -> ["blc-opt:   " ++ show n ++ " bits (" ++ show ((n + 7) `div` 8) ++ " bytes)"]) mBlcOptBits
            ++ maybe [] (\n -> ["iota-bits: " ++ show n ++ " bits (" ++ show ((n + 7) `div` 8) ++ " bytes)"]) mIotaBits
        )

-- ---------------------------------------------------------------------------
-- Negative tamper helpers for testing fail-closed checkLFDag rejection
-- ---------------------------------------------------------------------------

-- | Tamper with an 'LFDag' by dropping its final root node.
tamperLFDagDropLast :: LFDag -> LFDag
tamperLFDagDropLast [] = []
tamperLFDagDropLast [_] = []
tamperLFDagDropLast (x : xs) = x : tamperLFDagDropLast xs

-- | Tamper with an 'LFDag' by replacing the first entry's rule ID with @c + 1@.
tamperLFDagMutateFirstRule :: LFDag -> LFDag
tamperLFDagMutateFirstRule [] = []
tamperLFDagMutateFirstRule (DagApp c args : xs) = DagApp (Succ c) args : xs

-- | Tamper with an 'LFDag' by replacing the final entry's rule ID with @c + 1@.
tamperLFDagMutateRule :: LFDag -> LFDag
tamperLFDagMutateRule [] = []
tamperLFDagMutateRule [DagApp c args] = [DagApp (Succ c) args]
tamperLFDagMutateRule (x : xs) = x : tamperLFDagMutateRule xs

diagnoseDagFailure :: LFSig -> LFDag -> String
diagnoseDagFailure lfSig = go 0 []
  where
    ruleLabel :: Int -> String
    ruleLabel i
        | i < synCount = "SYN:" ++ show (decodeSynRule (toSharedNat i))
        | i < synCount + metaCount = "META:" ++ show (allMetaRules !! (i - synCount))
        | i < synCount + metaCount + judgeCount = "JUDGE:" ++ show (allJudgeRules !! (i - synCount - metaCount))
        | otherwise = "SIGDECL:" ++ show (i - synCount - metaCount - judgeCount)

    go :: Int -> [DagSlot] -> LFDag -> String
    go _ _ [] = "all nodes valid, root family mismatch"
    go idx tape (e@(DagApp c args) : rest) =
        case checkDagEntry lfSig (toSharedNat idx) tape e of
            Nothing ->
                "first failing node #"
                    ++ show idx
                    ++ " "
                    ++ ruleLabel (natToInt c)
                    ++ " args="
                    ++ show (map natToInt args)
            Just fam ->
                go (idx + 1) (MkDagSlot e fam : tape) rest

-- ---------------------------------------------------------------------------
-- Live self-bootstrapping execution of compiled checkLFDag (.blc and .comb)
-- ---------------------------------------------------------------------------

scottConBLC :: Int -> Int -> [BLCTerm] -> BLCTerm
scottConBLC n i args = wrapLams n (foldl BLApp (BLVar (n - 1 - i)) args)
  where
    wrapLams 0 t = t
    wrapLams k t = BLLam (wrapLams (k - 1) t)

encodeListBLC :: (a -> BLCTerm) -> [a] -> BLCTerm
encodeListBLC _ [] = scottConBLC 2 0 []
encodeListBLC f (x : xs) = scottConBLC 2 1 [f x, encodeListBLC f xs]

encodeTuple2BLC :: (a -> BLCTerm) -> (b -> BLCTerm) -> (a, b) -> BLCTerm
encodeTuple2BLC fa fb (a, b) = scottConBLC 1 0 [fa a, fb b]

-- | Scott-encode a 'Nat' as a closed 'BLCTerm' matching "DHCore.Dep.Comb.Lambda".
encodeNatBLC :: Nat -> BLCTerm
encodeNatBLC Zero = scottConBLC 2 0 []
encodeNatBLC (Succ n) = scottConBLC 2 1 [encodeNatBLC n]

-- | Scott-encode a 'Bit' list as a closed 'BLCTerm'.
encodeBitsBLC :: [Bit] -> BLCTerm
encodeBitsBLC = encodeListBLC encodeBit
  where
    encodeBit B0 = scottConBLC 2 0 []
    encodeBit B1 = scottConBLC 2 1 []

encodeLFKindBLC :: LFKind -> BLCTerm
encodeLFKindBLC LKType = scottConBLC 2 0 []
encodeLFKindBLC (LKPi a k) = scottConBLC 2 1 [encodeLFFamBLC a, encodeLFKindBLC k]

-- | Scott-encode an 'LFFam' as a closed 'BLCTerm'.
encodeLFFamBLC :: LFFam -> BLCTerm
encodeLFFamBLC (LFCon c) = scottConBLC 3 0 [encodeNatBLC c]
encodeLFFamBLC (LFPi a b) = scottConBLC 3 1 [encodeLFFamBLC a, encodeLFFamBLC b]
encodeLFFamBLC (LFApp a m) = scottConBLC 3 2 [encodeLFFamBLC a, encodeLFObjBLC m]

encodeLFObjBLC :: LFObj -> BLCTerm
encodeLFObjBLC (LOVar x) = scottConBLC 5 0 [encodeNatBLC x]
encodeLFObjBLC (LOCon c) = scottConBLC 5 1 [encodeNatBLC c]
encodeLFObjBLC (LOLam a m) = scottConBLC 5 2 [encodeLFFamBLC a, encodeLFObjBLC m]
encodeLFObjBLC (LOApp f a) = scottConBLC 5 3 [encodeLFObjBLC f, encodeLFObjBLC a]
encodeLFObjBLC (LOCast m eq) = scottConBLC 5 4 [encodeLFObjBLC m, encodeLFEqBLC eq]

encodeLOEqBLC :: LOEq -> BLCTerm
encodeLOEqBLC (LOERefl m) = scottConBLC 6 0 [encodeLFObjBLC m]
encodeLOEqBLC (LOESym p) = scottConBLC 6 1 [encodeLOEqBLC p]
encodeLOEqBLC (LOETrans p q) = scottConBLC 6 2 [encodeLOEqBLC p, encodeLOEqBLC q]
encodeLOEqBLC (LOEBeta a b arg) = scottConBLC 6 3 [encodeLFFamBLC a, encodeLFObjBLC b, encodeLFObjBLC arg]
encodeLOEqBLC (LOELam a p) = scottConBLC 6 4 [encodeLFFamBLC a, encodeLOEqBLC p]
encodeLOEqBLC (LOEApp p q) = scottConBLC 6 5 [encodeLOEqBLC p, encodeLOEqBLC q]

encodeLFEqBLC :: LFEq -> BLCTerm
encodeLFEqBLC (LEQRefl a) = scottConBLC 6 0 [encodeLFFamBLC a]
encodeLFEqBLC (LEQSym p) = scottConBLC 6 1 [encodeLFEqBLC p]
encodeLFEqBLC (LEQTrans p q) = scottConBLC 6 2 [encodeLFEqBLC p, encodeLFEqBLC q]
encodeLFEqBLC (LEQPi p q) = scottConBLC 6 3 [encodeLFEqBLC p, encodeLFEqBLC q]
encodeLFEqBLC (LEQApp p q) = scottConBLC 6 4 [encodeLFEqBLC p, encodeLOEqBLC q]
encodeLFEqBLC (LEQRule i a b) = scottConBLC 6 5 [encodeNatBLC i, encodeLFFamBLC a, encodeLFFamBLC b]

-- | Scott-encode an 'LFSig' as a closed 'BLCTerm'.
encodeLFSigBLC :: LFSig -> BLCTerm
encodeLFSigBLC (MkLFSig ks ods eqs) =
    scottConBLC
        1
        0
        [ encodeListBLC encodeLFKindBLC ks
        , encodeListBLC encodeLFFamBLC ods
        , encodeListBLC (encodeTuple2BLC encodeLFFamBLC encodeLFFamBLC) eqs
        ]

-- | Scott-encode an 'LFDag' as a closed 'BLCTerm'.
encodeLFDagBLC :: LFDag -> BLCTerm
encodeLFDagBLC = encodeListBLC encodeEntry
  where
    encodeEntry (DagApp r args) = scottConBLC 1 0 [encodeNatBLC r, encodeListBLC encodeNatBLC args]

-- | Apply a compiled @checkLFDag@ 'BLCTerm' to Scott-encoded @(sig, dag, target)@.
applyCheckLFDagBLC :: BLCTerm -> LFSig -> LFDag -> LFFam -> BLCTerm
applyCheckLFDagBLC checker sig dag target =
    BLApp (BLApp (BLApp checker (encodeLFSigBLC sig)) (encodeLFDagBLC dag)) (encodeLFFamBLC target)

-- | Apply a compiled @checkLFDagBits@ 'BLCTerm' to Scott-encoded @(sig, bits, target)@.
applyCheckLFDagBitsBLC :: BLCTerm -> LFSig -> [Bit] -> LFFam -> BLCTerm
applyCheckLFDagBitsBLC checker sig bits target =
    BLApp (BLApp (BLApp checker (encodeLFSigBLC sig)) (encodeBitsBLC bits)) (encodeLFFamBLC target)

-- | Unpack and parse an identity-framed @.blc@ binary into a closed 'BLCTerm'.
unpackCheckLFDagBLC :: BS.ByteString -> Either String BLCTerm
unpackCheckLFDagBLC packedBlc = do
    (mode, bits) <- unpackBitstream packedBlc
    case mode of
        CertBLC -> parseBLCString bits
        other -> Left ("expected packed .blc bitstream, got " ++ show other)

-- | Unpack an identity-framed @.blc@ @checkLFDag@ binary and execute it live via call-by-need 'readBLCBool'.
runCompiledCheckLFDagBLC :: Int -> BS.ByteString -> LFSig -> LFDag -> LFFam -> Either String (Maybe Bool, Int)
runCompiledCheckLFDagBLC fuel packedBlc sig dag target = do
    checker <- unpackCheckLFDagBLC packedBlc
    readBLCBool fuel (applyCheckLFDagBLC checker sig dag target)

-- | Unpack an identity-framed @.blc@ @checkLFDagBits@ binary and execute it live via call-by-need 'readBLCBool'.
runCompiledCheckLFDagBitsBLC :: Int -> BS.ByteString -> LFSig -> [Bit] -> LFFam -> Either String (Maybe Bool, Int)
runCompiledCheckLFDagBitsBLC fuel packedBlc sig bits target = do
    checker <- unpackCheckLFDagBLC packedBlc
    readBLCBool fuel (applyCheckLFDagBitsBLC checker sig bits target)

scottConComb :: Int -> Int -> [Comb.CombExpr] -> Comb.CombExpr
scottConComb 2 0 [] = Comb.CComb Comb.CK
scottConComb 2 1 [] = Comb.CComb Comb.CA
scottConComb n i args =
    let body = foldl (\acc a -> Comb.CApp (Comb.CApp (Comb.CComb Comb.CC) acc) a) (Comb.CComb Comb.CI) args
        dropTail 0 e = e
        dropTail k e = dropTail (k - 1) (Comb.CApp (Comb.CApp (Comb.CComb Comb.CB) (Comb.CComb Comb.CK)) e)
        dropHead 0 e = e
        dropHead k e = dropHead (k - 1) (Comb.CApp (Comb.CComb Comb.CK) e)
     in dropHead i (dropTail (n - 1 - i) body)

encodeListComb :: (a -> Comb.CombExpr) -> [a] -> Comb.CombExpr
encodeListComb _ [] = scottConComb 2 0 []
encodeListComb f (x : xs) = scottConComb 2 1 [f x, encodeListComb f xs]

encodeTuple2Comb :: (a -> Comb.CombExpr) -> (b -> Comb.CombExpr) -> (a, b) -> Comb.CombExpr
encodeTuple2Comb fa fb (a, b) = scottConComb 1 0 [fa a, fb b]

encodeNatComb :: Nat -> Comb.CombExpr
encodeNatComb Zero = scottConComb 2 0 []
encodeNatComb (Succ n) = scottConComb 2 1 [encodeNatComb n]

encodeLFKindComb :: LFKind -> Comb.CombExpr
encodeLFKindComb LKType = scottConComb 2 0 []
encodeLFKindComb (LKPi a k) = scottConComb 2 1 [encodeLFFamComb a, encodeLFKindComb k]

encodeLFFamComb :: LFFam -> Comb.CombExpr
encodeLFFamComb (LFCon c) = scottConComb 3 0 [encodeNatComb c]
encodeLFFamComb (LFPi a b) = scottConComb 3 1 [encodeLFFamComb a, encodeLFFamComb b]
encodeLFFamComb (LFApp a m) = scottConComb 3 2 [encodeLFFamComb a, encodeLFObjComb m]

encodeLFObjComb :: LFObj -> Comb.CombExpr
encodeLFObjComb (LOVar x) = scottConComb 5 0 [encodeNatComb x]
encodeLFObjComb (LOCon c) = scottConComb 5 1 [encodeNatComb c]
encodeLFObjComb (LOLam a m) = scottConComb 5 2 [encodeLFFamComb a, encodeLFObjComb m]
encodeLFObjComb (LOApp f a) = scottConComb 5 3 [encodeLFObjComb f, encodeLFObjComb a]
encodeLFObjComb (LOCast m eq) = scottConComb 5 4 [encodeLFObjComb m, encodeLFEqComb eq]

encodeLOEqComb :: LOEq -> Comb.CombExpr
encodeLOEqComb (LOERefl m) = scottConComb 6 0 [encodeLFObjComb m]
encodeLOEqComb (LOESym p) = scottConComb 6 1 [encodeLOEqComb p]
encodeLOEqComb (LOETrans p q) = scottConComb 6 2 [encodeLOEqComb p, encodeLOEqComb q]
encodeLOEqComb (LOEBeta a b arg) = scottConComb 6 3 [encodeLFFamComb a, encodeLFObjComb b, encodeLFObjComb arg]
encodeLOEqComb (LOELam a p) = scottConComb 6 4 [encodeLFFamComb a, encodeLOEqComb p]
encodeLOEqComb (LOEApp p q) = scottConComb 6 5 [encodeLOEqComb p, encodeLOEqComb q]

encodeLFEqComb :: LFEq -> Comb.CombExpr
encodeLFEqComb (LEQRefl a) = scottConComb 6 0 [encodeLFFamComb a]
encodeLFEqComb (LEQSym p) = scottConComb 6 1 [encodeLFEqComb p]
encodeLFEqComb (LEQTrans p q) = scottConComb 6 2 [encodeLFEqComb p, encodeLFEqComb q]
encodeLFEqComb (LEQPi p q) = scottConComb 6 3 [encodeLFEqComb p, encodeLFEqComb q]
encodeLFEqComb (LEQApp p q) = scottConComb 6 4 [encodeLFEqComb p, encodeLOEqComb q]
encodeLFEqComb (LEQRule i a b) = scottConComb 6 5 [encodeNatComb i, encodeLFFamComb a, encodeLFFamComb b]

encodeLFSigComb :: LFSig -> Comb.CombExpr
encodeLFSigComb (MkLFSig ks ods eqs) =
    scottConComb
        1
        0
        [ encodeListComb encodeLFKindComb ks
        , encodeListComb encodeLFFamComb ods
        , encodeListComb (encodeTuple2Comb encodeLFFamComb encodeLFFamComb) eqs
        ]

encodeLFDagComb :: LFDag -> Comb.CombExpr
encodeLFDagComb = encodeListComb encodeEntry
  where
    encodeEntry (DagApp r args) = scottConComb 1 0 [encodeNatComb r, encodeListComb encodeNatComb args]

-- | Precompile a Scott-encoded 'LFSig' directly into a linear-time MicroHs 'Comb.CombExpr'.
precompileLFSigComb :: LFSig -> Either String Comb.CombExpr
precompileLFSigComb = Right . encodeLFSigComb

-- | Apply a compiled MicroHs @checkLFDag@ 'Comb.CombExpr' to a precompiled signature and @(dag, target)@.
applyCheckLFDagCombPre :: Comb.CombExpr -> Comb.CombExpr -> LFDag -> LFFam -> Either String Comb.CombExpr
applyCheckLFDagCombPre checker sigC dag target =
    Right (Comb.CApp (Comb.CApp (Comb.CApp checker sigC) (encodeLFDagComb dag)) (encodeLFFamComb target))

-- | Apply a compiled MicroHs @checkLFDag@ 'Comb.CombExpr' to Scott-encoded @(sig, dag, target)@.
applyCheckLFDagComb :: Comb.CombExpr -> LFSig -> LFDag -> LFFam -> Either String Comb.CombExpr
applyCheckLFDagComb checker sig dag target = do
    sigC <- precompileLFSigComb sig
    applyCheckLFDagCombPre checker sigC dag target
