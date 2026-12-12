{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Verified typed Gödel System T fragment recognizer, compiler, and runtime
adequacy theorem for Dependent Core.

This module replaces untyped heuristics (such as checking for @Y_Tromp@ alone,
which misses non-terminating terms like @Omega@) with an explicit, structured
inductive fragment witness:

  * Layer 1 ('SystemTFragment' over 'LogicalHasType'): strictly 'EFix'-free
    monomorphic Level-0 System T fragment ('TDNat', finite 'TDEnum' including
    'Void'/'Unit'/'Bool', 'TDMatch', acyclic 'TDWrap' wrappers, acyclic
    monomorphic newtypes unfolded via 'skel0', ordinary/retained functions,
    erased index quantifiers, coercion arrows, casts, 'ELet', and non-recursive
    'ECase'/'ECaseR'). Compiled via 'compileSystemT'.
  * Layer 2 ('SystemTExtFragment' over 'LogicalWfSig' + 'HasType'): extends
    Layer 1 with strictly primitive-recursive 'Nat' recursion ('STF_PrimRecNat'
    and 'STF_PrimRecRNat', covering @DepPlus.plus@, @DepTag.deep@, @double@,
    @mul@) while enforcing strict positivity/acyclicity ('LogicalWfSig') and
    forbidding any occurrence of @f@ in the base branch or outside
    @EApp (EVar fIdx) (EVar mIdx)@ in the step branch. Compiled via
    'compileSystemTExt'.

Every compiled closed term receives:

  1. A well-typed Gödel System T combinator derivation 'HasSysT' (compatible
     with 'evalSysT', fuel-free weak-head numeral normalization
     'sysTNormalizes', and full non-deterministic strong normalization 'SNT'
     via 'sysTStronglyNormalizes' / 'compiledStronglyNormalizes').
  2. A machine-checked runtime adequacy proof 'RAdeq' linking erased Dependent
     Core evaluation ('eraseTerm', 'RStepsTo') to System T evaluation
     ('IsNumeral', 'TWhnfStepsTo').
  3. Verified fuel-free lowering into Scott lambda, MicroHs combinators,
     @{S, K}@, and single-combinator Barker Iota ('compileSystemTToLam',
     'compileSystemTToMhs', 'compileSystemTToSK', 'compileSystemTToIota').

See Note [Two-layer System T fragment and soundness guards].
-}
module DHCore.Dep.Hilbert.SystemTCompile (
    -- * Re-exports from syntax, core metatheory, and strong normalization
    module DHCore.Dep.Hilbert.SystemTCompileSyntax,
    module DHCore.Dep.Hilbert.SystemTCompileCore,
    module DHCore.Dep.Hilbert.SystemTCompileSN,

    -- * Certified System T signatures
    AllIndexKinds (..),
    AllErasedSlots (..),
    EnumConsOk (..),
    WrapSlotsOk (..),
    DeclShapeOk (..),
    SysTSigOkFrom (..),
    SysTSigOk,
    RecognizedSysTSig (..),
    checkSysTSig,
    decEqSlotTags,

    -- * Explicit inductive System T fragment witnesses
    IsTagBox (..),
    ErasedAltDescOk (..),
    WrapAltDescOk (..),
    LookupRecPair (..),
    EnumAltsFrag (..),
    EnumRAltsFrag (..),
    SystemTFragmentCore (..),
    ModesForCtx (..),
    SystemTFragment (..),
    SystemTExtFragment (..),
    embedLayer1ToExt,

    -- * Compiler, runtime adequacy, strong normalization, and verified end-to-end lowering
    CompiledSysT (..),
    compileSystemT,
    compileSystemTExt,
    CompiledSN (..),
    compiledStronglyNormalizes,
    compileSystemTSN,
    compileSystemTExtSN,
    CompiledNatResult (..),
    compiledHaltsNat,
    SystemTProbeResultWrapper (..),
    CompiledMhsResult (..),
    CompiledSKResult (..),
    CompiledIotaResult (..),
    compileSystemTToLam,
    compileSystemTToMhs,
    compileSystemTToSK,
    compileSystemTToIota,
    compileSystemTExtToIota,

    -- * Total fail-closed kernel recognizers
    RecognizedLogicalSysT (..),
    recognizeLogicalKind0,
    recognizeLogicalHasType0,
    recognizeLogicalBinding,
    recognizeLogicalNatClosure,
    recognizeSystemTFragment,
    recognizeLogicalSystemT,
    recognizeSystemTExt,
    recognizeClosedSystemT,
    recognizeClosedSystemTExt,
) where

import DHCore.Arith (LE (..), LTNat, Tri (..), leSuccR, ltLeTrans, tri)
import DHCore.Dep.Check (CheckRoles, Synth (..), checkKind, synth)
import DHCore.Dep.Comb.Confluence (CombHeadStepsTo)
import DHCore.Dep.Comb.Iota (IotaHeadStepsTo)
import DHCore.Dep.Comb.IotaSyntax (IotaTerm (..), appProbesI (..), skToIota (..))
import DHCore.Dep.Comb.Lambda (LTerm (..), appProbesL (..))
import DHCore.Dep.Comb.Syntax (CombTerm (..), appProbesC (..), compileOpt (..), lowerToSK (..))
import DHCore.Dep.Context (Insert (..), Is (..), Is2 (..), conPartsKArgs, entryAt, kindOfD, lookupVal, tConSpineSound, typeOfD, wfDeclAt)
import DHCore.Dep.Eq (eqE, eqKind, eqTy)
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.EraseThm.Runtime (RTerm (..), shiftRTerm (..), substRTerm (..))
import DHCore.Dep.EraseThm.Step (RStep (..), RStepsTo, eraseTerm (..), eraseTerms (..), rApplyOrd (..))
import DHCore.Dep.Hilbert.BetaSyntax (
    TTerm (..),
    TTy (..),
    isZeroTag (..),
    natToScottBoolLam (..),
 )
import DHCore.Dep.Hilbert.SystemT (
    HaltsNat (..),
    HasSysT (..),
    IsNumeral (..),
    SystemTProbeResult (..),
    TWhnfStep (..),
    TWhnfStepsTo (..),
    embedSystemTtoIota,
    embedSystemTtoLam,
    embedSystemTtoMhs,
    embedSystemTtoSK,
 )
import DHCore.Dep.Hilbert.SystemTCompileCore
import DHCore.Dep.Hilbert.SystemTCompileSN
import DHCore.Dep.Hilbert.SystemTCompileSyntax
import DHCore.Dep.Logical.FixDataFields (checkFixAltsShape)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..), DataPremises (..), dataFix (..), ihContext (..), positionCount (..))
import DHCore.Dep.Logical.FixNatRIh (retIhTy)
import DHCore.Dep.Logical.FixNatSyntax (
    LamB (..),
    arrsTy (..),
    lamsLen (..),
    natFixN (..),
    natFixR (..),
    retSuccCtx (..),
    retZeroCtx (..),
    telCtx (..),
    telLift (..),
 )
import DHCore.Dep.Logical.FixShape (DataFixParts (..), FixArrow (..), FixPi (..), NatFixParts (..), NatFixPartsR (..), dataFixParts, fixArrow, fixPi, natFixParts, natFixPartsR)
import DHCore.Dep.Logical.Positivity (
    DeclBoundTy (..),
    LogicalSig,
    checkDeclBoundTy,
    checkLogicalSig,
 )
import DHCore.Dep.Logical.Skeleton (
    DeclBoundSkel (..),
    DeclBoundSkels (..),
    NoTypeVarCtx (..),
    SkelTy (..),
    ValidU (..),
    logicalKindToValidU,
    skel0 (..),
 )
import DHCore.Dep.Logical.Typing (
    FieldKinds (..),
    Level (..),
    LogicalAltsOk (..),
    LogicalAltsROk (..),
    LogicalBranch (..),
    LogicalHasType (..),
    LogicalKArgs (..),
    LogicalKind (..),
    LogicalRuntimeType (..),
    LogicalSlotsOk (..),
    LogicalWfIdxKind (..),
    LogicalWfSig (..),
    logicalToHasKind,
    logicalToHasType,
    mkLogicalWfSig,
 )
import DHCore.Dep.Meta (kindToKArgs)
import DHCore.Dep.Prim (PrimTy (..))
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig (
    AlgDecl (..),
    AlgEq (..),
    Con (..),
    Decl (..),
    Eqn (..),
    FieldsOf (..),
    Found (..),
    Lookup (..),
    LookupAlg (..),
    RoleTable,
    Sig,
    Slot (..),
    declParams (..),
    galtTy (..),
    lookupAlgInd,
    lookupAlgUnique,
    lookupAt,
    lookupUnique,
    rigidDecl (..),
    slotOrder (..),
 )
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    ConSpine (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo,
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (TAll, TCoArr, TCoArrR, TCon, TMatchability, TPi, TPrim, TVar),
    altTy (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    matchFlagTag (..),
    reflect (..),
    revTys (..),
    shiftTy (..),
    substParamsD (..),
    tConApp (..),
    tConSpine (..),
    tyArgs (..),
 )
import qualified DHCore.Dep.Syntax as S
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    Entry (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    LookupEntry (..),
    RolesSig,
    RuntimeType (..),
    SlotsOk (..),
    WfCon (..),
    WfCons (..),
    WfDecls (..),
    WfKind (..),
    WfSig,
    WfSlots (..),
    paramCtx (..),
    paramCtxAcc (..),
    shiftEntry (..),
 )
import DHCore.Dep.Weaken (kindWk)
import DHCore.Type (decEqNat)
import Data.Decision (Dec (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (leRefl, ltZeroSucc)
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

{- Note [Two-layer System T fragment and soundness guards]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
To guarantee strong normalization and runtime adequacy without untyped
heuristics, both fragment layers enforce two hard soundness guards:

  1. Strict positivity and wrapper acyclicity ('LogicalWfSig' + 'SysTSigOk'):
     Both Layer 1 ('SystemTFragment') and Layer 2 ('SystemTExtFragment') require
     'LogicalWfSig sig', excluding negative datatypes, cyclic newtypes, type
     families, and impredicative existentials. In 'SysTSigOk', every algebraic
     wrapper 'SDWrap' must additionally satisfy 'DeclBoundTy d f' and
     'DeclBoundSkel d (skel0 sig rt f)', guaranteeing that every referenced
     declaration @d'@ satisfies @d' < d@ strictly. Self-recursive or mutually
     cyclic wrappers (@data Loop = MkLoop Loop@) are therefore impossible.

  2. Primitive-recursion discipline in Layer 2 ('STF_PrimRecNat',
     'STF_PrimRecRNat'): Every 'EFix' in Layer 2 must match a direct 'Nat'
     elimination on its first parameter. The recursive binder @f@ receives mode
     'VMForbidden' in the zero branch (making any reference to @f@ impossible)
     and mode 'VMRecResult' in the successor branch (rejected by 'STF_Var' and
     accessible solely through 'STF_RecCall' in the exact syntactic form
     @EApp (EVar (Succ (Succ mIdx))) (EVar mIdx)@). Unapplied @f@, @f (S m)@,
     multi-step recursion (@half@), and general fixpoints fail closed.

The rules 'LTyFixNat' and 'LTyFixNatR' admit recursor-shaped fixed
points over Peano data (PLAN.md, Slice 15, D1). 'recognizeLogicalBinding'
can give either rule at the head of a checked binding. Layer 1 fails
closed on 'EFix'. See Note [Recognizing a fixed point at the head of a
binding].
-}

reveal :: forall {a :: Type}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

--------------------------------------------------------------------------------
-- Section 1: Decidable equality helpers and table/skeleton lemmas
--------------------------------------------------------------------------------

decEqPrimTy :: foreach (p1 :: PrimTy) (p2 :: PrimTy) -> Maybe (p1 :~: p2)
decEqPrimTy PInt PInt = Just Refl
decEqPrimTy PChar PChar = Just Refl
decEqPrimTy PWord PWord = Just Refl
decEqPrimTy PFloat PFloat = Just Refl
decEqPrimTy PDouble PDouble = Just Refl
decEqPrimTy PByteArray PByteArray = Just Refl
decEqPrimTy PUnit PUnit = Just Refl
decEqPrimTy _ _ = Nothing

decEqSkel :: foreach (s1 :: SkelTy) (s2 :: SkelTy) -> Maybe (s1 :~: s2)
decEqSkel SKMatch SKMatch = Just Refl
decEqSkel SKMult SKMult = Just Refl
decEqSkel (SKPrim p1) (SKPrim p2) = case decEqPrimTy p1 p2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
decEqSkel (SKArr a1 b1) (SKArr a2 b2) = case decEqSkel a1 a2 of
    Just Refl -> case decEqSkel b1 b2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
decEqSkel (SKBox b1) (SKBox b2) = case decEqSkel b1 b2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
decEqSkel (SKCoArr b1) (SKCoArr b2) = case decEqSkel b1 b2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
decEqSkel (SKCoArrR b1) (SKCoArrR b2) = case decEqSkel b1 b2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
decEqSkel (SKCon d1 args1) (SKCon d2 args2) = case decEqNat d1 d2 of
    Yes Refl -> case decEqSkels args1 args2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    No _ -> Nothing
decEqSkel _ _ = Nothing

decEqSkels :: foreach (xs :: List SkelTy) (ys :: List SkelTy) -> Maybe (xs :~: ys)
decEqSkels [] [] = Just Refl
decEqSkels (x : xs) (y : ys) = case decEqSkel x y of
    Just Refl -> case decEqSkels xs ys of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
decEqSkels _ _ = Nothing

decEqSlotTag :: foreach (t1 :: SlotTag) (t2 :: SlotTag) -> Maybe (t1 :~: t2)
decEqSlotTag TagTy TagTy = Just Refl
decEqSlotTag TagTyK TagTyK = Just Refl
decEqSlotTag TagTyArr TagTyArr = Just Refl
decEqSlotTag TagCo TagCo = Just Refl
decEqSlotTag TagPrim TagPrim = Just Refl
decEqSlotTag TagTm TagTm = Just Refl
decEqSlotTag _ _ = Nothing

decEqSlotTags :: foreach (xs :: List SlotTag) (ys :: List SlotTag) -> Maybe (xs :~: ys)
decEqSlotTags [] [] = Just Refl
decEqSlotTags (x : xs) (y : ys) = case decEqSlotTag x y of
    Just Refl -> case decEqSlotTags xs ys of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
decEqSlotTags _ _ = Nothing

decEqSlotTagLists :: foreach (xs :: List (List SlotTag)) (ys :: List (List SlotTag)) -> Maybe (xs :~: ys)
decEqSlotTagLists [] [] = Just Refl
decEqSlotTagLists (x : xs) (y : ys) = case decEqSlotTags x y of
    Just Refl -> case decEqSlotTagLists xs ys of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
decEqSlotTagLists _ _ = Nothing

decEqSysTTyDesc :: foreach (d1 :: SysTTyDesc) (d2 :: SysTTyDesc) -> Maybe (d1 :~: d2)
decEqSysTTyDesc (TDNat n1) (TDNat n2) = case decEqNat n1 n2 of
    Yes Refl -> Just Refl
    No _ -> Nothing
decEqSysTTyDesc (TDEnum d1 k1 o1) (TDEnum d2 k2 o2) = case decEqNat d1 d2 of
    Yes Refl -> case decEqNat k1 k2 of
        Yes Refl -> case decEqSlotTagLists o1 o2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        No _ -> Nothing
    No _ -> Nothing
decEqSysTTyDesc TDMatch TDMatch = Just Refl
decEqSysTTyDesc (TDWrap d1 o1 i1) (TDWrap d2 o2 i2) = case decEqNat d1 d2 of
    Yes Refl -> case decEqSlotTags o1 o2 of
        Just Refl -> case decEqSysTTyDesc i1 i2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    No _ -> Nothing
decEqSysTTyDesc (TDArr a1 b1) (TDArr a2 b2) = case decEqSysTTyDesc a1 a2 of
    Just Refl -> case decEqSysTTyDesc b1 b2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
decEqSysTTyDesc (TDBox b1) (TDBox b2) = case decEqSysTTyDesc b1 b2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
decEqSysTTyDesc (TDCoArr b1) (TDCoArr b2) = case decEqSysTTyDesc b1 b2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
decEqSysTTyDesc (TDCoArrR b1) (TDCoArrR b2) = case decEqSysTTyDesc b1 b2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
decEqSysTTyDesc _ _ = Nothing

-- | Witness that 'skelToDesc' recovers a descriptor whose 'descToSkel' equals the input shape.
skelToDescSound ::
    foreach (tbl :: SysTSigTable) (s :: SkelTy) (desc :: SysTTyDesc) ->
    skelToDesc tbl s :~: Just desc ->
    descToSkel desc :~: s
skelToDescSound _ SKMatch _ Refl = Refl
skelToDescSound _ SKMult _ eq = case eq of {}
skelToDescSound _ (SKPrim _) _ eq = case eq of {}
skelToDescSound tbl (SKArr a b) desc eq = case reveal (skelToDesc tbl a) of
    Reveal Nothing Refl -> case eq of {}
    Reveal (Just da) Refl -> case reveal (skelToDesc tbl b) of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just db) Refl -> case eq of
            Refl -> case skelToDescSound tbl a da Refl of
                Refl -> case skelToDescSound tbl b db Refl of
                    Refl -> Refl
skelToDescSound tbl (SKBox b) desc eq = case reveal (skelToDesc tbl b) of
    Reveal Nothing Refl -> case eq of {}
    Reveal (Just db) Refl -> case eq of
        Refl -> case skelToDescSound tbl b db Refl of Refl -> Refl
skelToDescSound tbl (SKCoArr b) desc eq = case reveal (skelToDesc tbl b) of
    Reveal Nothing Refl -> case eq of {}
    Reveal (Just db) Refl -> case eq of
        Refl -> case skelToDescSound tbl b db Refl of Refl -> Refl
skelToDescSound tbl (SKCoArrR b) desc eq = case reveal (skelToDesc tbl b) of
    Reveal Nothing Refl -> case eq of {}
    Reveal (Just db) Refl -> case eq of
        Refl -> case skelToDescSound tbl b db Refl of Refl -> Refl
skelToDescSound tbl (SKCon d []) desc eq = case reveal (lookupDeclDesc tbl d) of
    Reveal Nothing Refl -> case eq of {}
    Reveal (Just SDNat) Refl -> case eq of Refl -> Refl
    Reveal (Just (SDEnum _ _)) Refl -> case eq of Refl -> Refl
    Reveal (Just (SDWrap _ _)) Refl -> case eq of Refl -> Refl
skelToDescSound _ (SKCon _ (_ : _)) _ eq = case eq of {}

-- | Decide @DeclBoundSkel bound s@ on a concrete 'SkelTy'.
checkDeclBoundSkel :: foreach (bound :: Nat) (s :: SkelTy) -> Maybe (DeclBoundSkel bound s)
checkDeclBoundSkel _ SKMatch = Just DBSKMatch
checkDeclBoundSkel _ SKMult = Just DBSKMult
checkDeclBoundSkel _ (SKPrim _) = Just DBSKPrim
checkDeclBoundSkel b (SKArr x y) = case checkDeclBoundSkel b x of
    Nothing -> Nothing
    Just dx -> case checkDeclBoundSkel b y of
        Nothing -> Nothing
        Just dy -> Just (DBSKArr dx dy)
checkDeclBoundSkel b (SKBox x) = case checkDeclBoundSkel b x of
    Nothing -> Nothing
    Just dx -> Just (DBSKBox dx)
checkDeclBoundSkel b (SKCoArr x) = case checkDeclBoundSkel b x of
    Nothing -> Nothing
    Just dx -> Just (DBSKCoArr dx)
checkDeclBoundSkel b (SKCoArrR x) = case checkDeclBoundSkel b x of
    Nothing -> Nothing
    Just dx -> Just (DBSKCoArrR dx)
checkDeclBoundSkel b (SKCon d args) = case tri d b of
    TriLt lt -> case checkDeclBoundSkels b args of
        Nothing -> Nothing
        Just dargs -> Just (DBSKCon lt dargs)
    TriEq _ -> Nothing
    TriGt _ _ _ -> Nothing

checkDeclBoundSkels :: foreach (bound :: Nat) (xs :: List SkelTy) -> Maybe (DeclBoundSkels bound xs)
checkDeclBoundSkels _ [] = Just DBSKNil
checkDeclBoundSkels b (x : xs) = case checkDeclBoundSkel b x of
    Nothing -> Nothing
    Just dx -> case checkDeclBoundSkels b xs of
        Nothing -> Nothing
        Just dxs -> Just (DBSKCons dx dxs)

declBoundSkelWeaken :: LE b1 b2 -> DeclBoundSkel b1 s -> DeclBoundSkel b2 s
declBoundSkelWeaken _ DBSKMatch = DBSKMatch
declBoundSkelWeaken _ DBSKMult = DBSKMult
declBoundSkelWeaken _ DBSKPrim = DBSKPrim
declBoundSkelWeaken le (DBSKArr a b) = DBSKArr (declBoundSkelWeaken le a) (declBoundSkelWeaken le b)
declBoundSkelWeaken le (DBSKBox b) = DBSKBox (declBoundSkelWeaken le b)
declBoundSkelWeaken le (DBSKCoArr b) = DBSKCoArr (declBoundSkelWeaken le b)
declBoundSkelWeaken le (DBSKCoArrR b) = DBSKCoArrR (declBoundSkelWeaken le b)
declBoundSkelWeaken le (DBSKCon lt args) = DBSKCon (ltLeTrans lt le) (declBoundSkelsWeaken le args)

declBoundSkelsWeaken :: LE b1 b2 -> DeclBoundSkels b1 xs -> DeclBoundSkels b2 xs
declBoundSkelsWeaken _ DBSKNil = DBSKNil
declBoundSkelsWeaken le (DBSKCons x xs) = DBSKCons (declBoundSkelWeaken le x) (declBoundSkelsWeaken le xs)

lookupDeclDescAppend ::
    foreach (pref :: SysTSigTable) (suf :: SysTSigTable) (d :: Nat) ->
    LTNat d (lenTbl pref) ->
    lookupDeclDesc (appendTbl pref suf) d :~: lookupDeclDesc pref d
lookupDeclDescAppend [] _ _ lt = case lt of {}
lookupDeclDescAppend (_ : _) _ Zero _ = Refl
lookupDeclDescAppend (_ : pref) suf (Succ d) (LESucc lt) = lookupDeclDescAppend pref suf d lt

skelToDescAppend ::
    foreach (pref :: SysTSigTable) (suf :: SysTSigTable) (s :: SkelTy) ->
    DeclBoundSkel (lenTbl pref) s ->
    skelToDesc (appendTbl pref suf) s :~: skelToDesc pref s
skelToDescAppend _ _ SKMatch DBSKMatch = Refl
skelToDescAppend _ _ SKMult DBSKMult = Refl
skelToDescAppend _ _ (SKPrim _) DBSKPrim = Refl
skelToDescAppend pref suf (SKArr a b) (DBSKArr da db) =
    case skelToDescAppend pref suf a da of
        Refl -> case reveal (skelToDesc pref a) of
            Reveal Nothing Refl -> Refl
            Reveal (Just _) Refl -> case skelToDescAppend pref suf b db of
                Refl -> Refl
skelToDescAppend pref suf (SKBox b) (DBSKBox db) =
    case skelToDescAppend pref suf b db of Refl -> Refl
skelToDescAppend pref suf (SKCoArr b) (DBSKCoArr db) =
    case skelToDescAppend pref suf b db of Refl -> Refl
skelToDescAppend pref suf (SKCoArrR b) (DBSKCoArrR db) =
    case skelToDescAppend pref suf b db of Refl -> Refl
skelToDescAppend pref suf (SKCon d []) (DBSKCon lt _) =
    case lookupDeclDescAppend pref suf d lt of Refl -> Refl
skelToDescAppend _ _ (SKCon _ (_ : _)) _ = Refl

lenAppendSnoc ::
    foreach (pref :: SysTSigTable) (x :: Maybe SysTDeclDesc) ->
    lenTbl (appendTbl pref [x]) :~: Succ (lenTbl pref)
lenAppendSnoc [] _ = Refl
lenAppendSnoc (_ : pref) x = case lenAppendSnoc pref x of Refl -> Refl

appendSnocAssoc ::
    foreach (pref :: SysTSigTable) (x :: Maybe SysTDeclDesc) (suf :: SysTSigTable) ->
    appendTbl (appendTbl pref [x]) suf :~: appendTbl pref (x : suf)
appendSnocAssoc [] _ _ = Refl
appendSnocAssoc (_ : pref) x suf = case appendSnocAssoc pref x suf of Refl -> Refl

--------------------------------------------------------------------------------
-- Section 2: Certified System T signatures (Guard #1: strict positivity + acyclic wrappers)
--------------------------------------------------------------------------------

-- | Every parameter kind of a declaration is an index kind @KTy _@ (zero 'KType' parameters).
type AllIndexKinds :: List Kind -> Type
data AllIndexKinds ks where
    AIKNil :: AllIndexKinds []
    AIKCons :: AllIndexKinds ks -> AllIndexKinds (KTy a : ks)

checkAllIndexKinds :: foreach (ks :: List Kind) -> Maybe (AllIndexKinds ks)
checkAllIndexKinds [] = Just AIKNil
checkAllIndexKinds (KTy _ : ks) = case checkAllIndexKinds ks of
    Just rest -> Just (AIKCons rest)
    Nothing -> Nothing
checkAllIndexKinds (_ : _) = Nothing

allIndexKindsNoTypeVarAcc ::
    foreach (acc :: List Entry) (ks :: List Kind) ->
    NoTypeVarCtx acc ->
    AllIndexKinds ks ->
    NoTypeVarCtx (paramCtxAcc acc ks)
allIndexKindsNoTypeVarAcc _ [] ntv AIKNil = ntv
allIndexKindsNoTypeVarAcc acc (KTy a : ks) ntv (AIKCons rest) = allIndexKindsNoTypeVarAcc (EType (KTy a) : acc) ks (NTVTypeIdx ntv) rest

allIndexKindsNoTypeVar :: foreach (ks :: List Kind) -> AllIndexKinds ks -> NoTypeVarCtx (paramCtx ks)
allIndexKindsNoTypeVar ks = allIndexKindsNoTypeVarAcc [] ks NTVNil

-- | Every slot of a constructor telescope is erased (index existential or coercion equation).
type AllErasedSlots :: List Slot -> Type
data AllErasedSlots slots where
    AESNil :: AllErasedSlots []
    AESExIdx :: AllErasedSlots slots -> AllErasedSlots (SEx (KTy a) : slots)
    AESEq :: AllErasedSlots slots -> AllErasedSlots (SEq eq : slots)
    AESEqR :: AllErasedSlots slots -> AllErasedSlots (SEqR eq : slots)

checkAllErasedSlots :: foreach (slots :: List Slot) -> Maybe (AllErasedSlots slots)
checkAllErasedSlots [] = Just AESNil
checkAllErasedSlots (SEx (KTy _) : rest) = case checkAllErasedSlots rest of
    Just r -> Just (AESExIdx r)
    Nothing -> Nothing
checkAllErasedSlots (SEq _ : rest) = case checkAllErasedSlots rest of
    Just r -> Just (AESEq r)
    Nothing -> Nothing
checkAllErasedSlots (SEqR _ : rest) = case checkAllErasedSlots rest of
    Just r -> Just (AESEqR r)
    Nothing -> Nothing
checkAllErasedSlots (_ : _) = Nothing

-- | Every erased constructor telescope has an erased-only 'slotOrder'.
erasedSlotsTags :: AllErasedSlots slots -> AllErasedTags (slotOrder slots)
erasedSlotsTags AESNil = AETNil
erasedSlotsTags (AESExIdx rest) = AETCons EraseTyK (erasedSlotsTags rest)
erasedSlotsTags (AESEq rest) = AETCons EraseCo (erasedSlotsTags rest)
erasedSlotsTags (AESEqR rest) = AETCons EraseCo (erasedSlotsTags rest)

-- | Every constructor of a finite enumeration has erased-only slots, counting @k@ constructors.
type EnumConsOk :: List Con -> Nat -> List (List SlotTag) -> Type
data EnumConsOk cs k ords where
    ECNil :: EnumConsOk [] Zero []
    ECCons ::
        AllErasedSlots slots ->
        EnumConsOk cs k ords ->
        EnumConsOk (MkCon slots : cs) (Succ k) (slotOrder slots : ords)

data CheckedEnumCons cs where
    MkCheckedEnumCons ::
        foreach (k :: Nat) (ords :: List (List SlotTag)) ->
        EnumConsOk cs k ords ->
        CheckedEnumCons cs

checkEnumCons :: foreach (cs :: List Con) -> Maybe (CheckedEnumCons cs)
checkEnumCons [] = Just (MkCheckedEnumCons Zero [] ECNil)
checkEnumCons (MkCon slots : rest) = case checkAllErasedSlots slots of
    Nothing -> Nothing
    Just aes -> case checkEnumCons rest of
        Nothing -> Nothing
        Just (MkCheckedEnumCons k ords ec) ->
            Just (MkCheckedEnumCons (Succ k) (slotOrder slots : ords) (ECCons aes ec))

data EnumConInfo ords k i slots where
    MkEnumConInfo ::
        LTNat i k ->
        Lookup ords i (slotOrder slots) ->
        AllErasedSlots slots ->
        EnumConInfo ords k i slots

lookupEnumCon ::
    EnumConsOk cs k ords ->
    Lookup cs i (MkCon slots) ->
    EnumConInfo ords k i slots
lookupEnumCon (ECCons aes _) LHere = MkEnumConInfo ltZeroSucc LHere aes
lookupEnumCon (ECCons _ rest) (LThere l) = case lookupEnumCon rest l of
    MkEnumConInfo lt lk aes -> MkEnumConInfo (LESucc lt) (LThere lk) aes
lookupEnumCon ECNil l = case l of {}

{- | Single-constructor single-runtime-field algebraic wrapper slots.
Enforces Soundness Guard #1: 'DeclBoundTy d f' and 'DeclBoundSkel d (skel0 sig rt f)'
guarantee every declaration referenced inside @f@ has index strictly below @d@.
-}
type WrapSlotsOk :: Sig -> RoleTable -> SysTSigTable -> Nat -> List Slot -> SysTTyDesc -> Type
data WrapSlotsOk sig rt tbl d slots inner where
    WSOField ::
        DeclBoundTy d f ->
        DeclBoundSkel d (skel0 sig rt f) ->
        ValidU sig rt (eraseTy f) ->
        skelToDesc tbl (skel0 sig rt f) :~: Just inner ->
        AllErasedSlots post ->
        WrapSlotsOk sig rt tbl d (SField mp f : post) inner
    WSOExIdx ::
        WrapSlotsOk sig rt tbl d rest inner ->
        WrapSlotsOk sig rt tbl d (SEx (KTy a) : rest) inner
    WSOEq ::
        WrapSlotsOk sig rt tbl d rest inner ->
        WrapSlotsOk sig rt tbl d (SEq eq : rest) inner
    WSOEqR ::
        WrapSlotsOk sig rt tbl d rest inner ->
        WrapSlotsOk sig rt tbl d (SEqR eq : rest) inner

wrapSlotsOneFieldTags :: WrapSlotsOk sig rt tbl d slots inner -> OneFieldTags (slotOrder slots)
wrapSlotsOneFieldTags (WSOField _ _ _ _ post) = OFTField (erasedSlotsTags post)
wrapSlotsOneFieldTags (WSOExIdx rest) = OFTErased EraseTyK (wrapSlotsOneFieldTags rest)
wrapSlotsOneFieldTags (WSOEq rest) = OFTErased EraseCo (wrapSlotsOneFieldTags rest)
wrapSlotsOneFieldTags (WSOEqR rest) = OFTErased EraseCo (wrapSlotsOneFieldTags rest)

weakenWrapSlotsOk ::
    foreach (sig :: Sig) (rt :: RoleTable) (pref :: SysTSigTable) (suf :: SysTSigTable) (d :: Nat) (slots :: List Slot) (inner :: SysTTyDesc) ->
    LE d (lenTbl pref) ->
    WrapSlotsOk sig rt pref d slots inner ->
    WrapSlotsOk sig rt (appendTbl pref suf) d slots inner
weakenWrapSlotsOk sig rt pref suf d (SField _ f : post) inner le (WSOField dbt dbs vu eq aet) =
    case skelToDescAppend pref suf (skel0 sig rt f) (declBoundSkelWeaken le dbs) of
        Refl -> WSOField dbt dbs vu eq aet
weakenWrapSlotsOk sig rt pref suf d (SEx _ : rest) inner le (WSOExIdx w) =
    WSOExIdx (weakenWrapSlotsOk sig rt pref suf d rest inner le w)
weakenWrapSlotsOk sig rt pref suf d (SEq _ : rest) inner le (WSOEq w) =
    WSOEq (weakenWrapSlotsOk sig rt pref suf d rest inner le w)
weakenWrapSlotsOk sig rt pref suf d (SEqR _ : rest) inner le (WSOEqR w) =
    WSOEqR (weakenWrapSlotsOk sig rt pref suf d rest inner le w)

-- | Certified shape of one System T declaration at index @d@.
type DeclShapeOk :: Sig -> RoleTable -> SysTSigTable -> Nat -> Decl -> SysTDeclDesc -> Type
data DeclShapeOk sig rt tbl d decl shape where
    DSOkNat ::
        DeclShapeOk sig rt tbl d (MkDecl [] [MkCon [], MkCon [SField mp (TCon d)]]) SDNat
    DSOkEnum ::
        AllIndexKinds ks ->
        EnumConsOk cs k ords ->
        DeclShapeOk sig rt tbl d (MkDecl ks cs) (SDEnum k ords)
    DSOkWrap ::
        AllIndexKinds ks ->
        WrapSlotsOk sig rt tbl d slots inner ->
        DeclShapeOk sig rt tbl d (MkDecl ks [MkCon slots]) (SDWrap (slotOrder slots) inner)

unconsList :: foreach (xs :: List a) -> xs :~: (y : ys) -> Is2 y ys
unconsList [] eq = case eq of {}
unconsList (y : ys) Refl = Is2 y ys

unSuccNat :: foreach (n :: Nat) -> n :~: Succ m -> Is m
unSuccNat Zero eq = case eq of {}
unSuccNat (Succ m) Refl = Is m

unMkCon :: foreach (c :: Con) -> c :~: MkCon slots -> Is slots
unMkCon (MkCon slots) Refl = Is slots

unWrapDecl :: foreach (decl :: Decl) -> decl :~: MkDecl ks [MkCon slots] -> Is slots
unWrapDecl (MkDecl _ cs) Refl = case unconsList cs Refl of
    Is2 c0 _ -> unMkCon c0 Refl
unWrapDecl (MkNewDecl _ _) eq = case eq of {}
unWrapDecl (MkFamilyDecl _ _ _) eq = case eq of {}

unSDWrap :: foreach (shape :: SysTDeclDesc) -> shape :~: SDWrap ord inner -> Is inner
unSDWrap (SDWrap _ inner) Refl = Is inner
unSDWrap SDNat eq = case eq of {}
unSDWrap (SDEnum _ _) eq = case eq of {}

weakenDeclShapeOk ::
    foreach (sig :: Sig) (rt :: RoleTable) (pref :: SysTSigTable) (suf :: SysTSigTable) (d :: Nat) (decl :: Decl) (shape :: SysTDeclDesc) ->
    LE d (lenTbl pref) ->
    DeclShapeOk sig rt pref d decl shape ->
    DeclShapeOk sig rt (appendTbl pref suf) d decl shape
weakenDeclShapeOk sig rt pref suf d decl shape le dso = case dso of
    DSOkNat -> DSOkNat
    DSOkEnum aik ec -> DSOkEnum aik ec
    DSOkWrap aik wso -> case unWrapDecl decl Refl of
        Is slots -> case unSDWrap shape Refl of
            Is inner -> DSOkWrap aik (weakenWrapSlotsOk sig rt pref suf d slots inner le wso)

-- | Inductive certification of a System T signature table against @sig@.
type SysTSigOkFrom :: Nat -> Sig -> RoleTable -> SysTSigTable -> Sig -> SysTSigTable -> Type
data SysTSigOkFrom d sig rt tbl remSig remTbl where
    STSOkNil :: SysTSigOkFrom d sig rt tbl [] []
    STSOkSkip ::
        SysTSigOkFrom (Succ d) sig rt tbl remSig remTbl ->
        SysTSigOkFrom d sig rt tbl (decl : remSig) (Nothing : remTbl)
    STSOkKeep ::
        Lookup sig d decl ->
        DeclShapeOk sig rt tbl d decl shape ->
        SysTSigOkFrom (Succ d) sig rt tbl remSig remTbl ->
        SysTSigOkFrom d sig rt tbl (decl : remSig) (Just shape : remTbl)

-- | Full certified System T signature table for @sig@ and role table @rt@.
type SysTSigOk sig rt tbl = SysTSigOkFrom Zero sig rt tbl sig tbl

-- | Result of classifying a 'LogicalWfSig' into a certified System T signature table.
type RecognizedSysTSig :: Sig -> Type
data RecognizedSysTSig sig where
    MkRecognizedSysTSig ::
        foreach (rt :: RoleTable) (tbl :: SysTSigTable) ->
        WfSig sig ->
        LogicalSig sig ->
        LeastRoles sig rt ->
        SysTSigOk sig rt tbl ->
        RecognizedSysTSig sig

data DeclOkAt sig rt tbl d shape where
    MkDeclOkAt ::
        foreach (decl :: Decl) ->
        Lookup sig d decl ->
        DeclShapeOk sig rt tbl d decl shape ->
        DeclOkAt sig rt tbl d shape

plusZeroRight :: foreach (n :: Nat) -> plus n Zero :~: n
plusZeroRight Zero = Refl
plusZeroRight (Succ n) = case plusZeroRight n of Refl -> Refl

plusSuccRight :: foreach (n :: Nat) (m :: Nat) -> plus n (Succ m) :~: plus (Succ n) m
plusSuccRight Zero _ = Refl
plusSuccRight (Succ n) m = case plusSuccRight n m of Refl -> Refl

lookupSysTSigOkFrom ::
    forall sig rt tbl remSig remTbl d shape.
    foreach (sig' :: Sig) (off :: Nat) (idx :: Nat) ->
    sig' :~: sig ->
    SysTSigOkFrom off sig rt tbl remSig remTbl ->
    lookupDeclDesc remTbl idx :~: Just shape ->
    plus off idx :~: d ->
    DeclOkAt sig rt tbl d shape
lookupSysTSigOkFrom _ _ _ _ STSOkNil eq _ = case eq of {}
lookupSysTSigOkFrom _ _ Zero _ (STSOkSkip _) eq _ = case eq of {}
lookupSysTSigOkFrom sig' off Zero Refl (STSOkKeep ld dso _) Refl eqD =
    case plusZeroRight off of
        Refl -> case eqD of
            Refl -> case lookupVal sig' ld of
                Is decl -> MkDeclOkAt decl ld dso
lookupSysTSigOkFrom sig' off (Succ i) eqS (STSOkSkip rest) eq eqD =
    case plusSuccRight off i of
        Refl -> lookupSysTSigOkFrom sig' (Succ off) i eqS rest eq eqD
lookupSysTSigOkFrom sig' off (Succ i) eqS (STSOkKeep _ _ rest) eq eqD =
    case plusSuccRight off i of
        Refl -> lookupSysTSigOkFrom sig' (Succ off) i eqS rest eq eqD

lookupSysTSigOk ::
    foreach (sig :: Sig) (d :: Nat) ->
    SysTSigOk sig rt tbl ->
    lookupDeclDesc tbl d :~: Just shape ->
    DeclOkAt sig rt tbl d shape
lookupSysTSigOk sig d ok eq = lookupSysTSigOkFrom sig Zero d Refl ok eq Refl

--------------------------------------------------------------------------------
-- Section 3: Explicit inductive System T fragment witnesses
--------------------------------------------------------------------------------

-- | Witness that a slot tag corresponds to a type/index abstraction ('RBox' / 'RUnbox').
type IsTagBox :: SlotTag -> Type
data IsTagBox t where
    ITB_Ty :: IsTagBox TagTy
    ITB_TyK :: IsTagBox TagTyK
    ITB_TyArr :: IsTagBox TagTyArr

-- | Witness matching a constructor's erased-slot prefix against its case-alternative descriptor.
type ErasedAltDescOk :: List SlotTag -> SysTTyDesc -> SysTTyDesc -> Type
data ErasedAltDescOk ord descR altDesc where
    EADNil :: ErasedAltDescOk [] descR descR
    EADBox :: IsTagBox t -> ErasedAltDescOk ord descR inner -> ErasedAltDescOk (t : ord) descR (TDBox inner)
    EADCo :: ErasedAltDescOk ord descR inner -> ErasedAltDescOk (TagCo : ord) descR (TDCoArr inner)
    EADCoR :: ErasedAltDescOk ord descR inner -> ErasedAltDescOk (TagCo : ord) descR (TDCoArrR inner)

-- | Witness matching a wrapper constructor's single-field slot order against its case-alternative descriptor.
type WrapAltDescOk :: List SlotTag -> SysTTyDesc -> SysTTyDesc -> SysTTyDesc -> Type
data WrapAltDescOk ord inner descR altDesc where
    WADField ::
        ErasedAltDescOk post descR after ->
        WrapAltDescOk (TagTm : post) inner descR (TDArr inner after)
    WADBox ::
        IsTagBox t ->
        WrapAltDescOk rest inner descR body ->
        WrapAltDescOk (t : rest) inner descR (TDBox body)
    WADCo ::
        WrapAltDescOk rest inner descR body ->
        WrapAltDescOk (TagCo : rest) inner descR (TDCoArr body)
    WADCoR ::
        WrapAltDescOk rest inner descR body ->
        WrapAltDescOk (TagCo : rest) inner descR (TDCoArrR body)

-- | Witness that @mIdx@ is a primitive-recursion predecessor paired with its 'VMRecResult' at @Succ (Succ mIdx)@.
type LookupRecPair :: List VarMode -> Nat -> SysTTyDesc -> Type
data LookupRecPair modes mIdx descRes where
    LRPHere ::
        LookupRecPair
            (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes)
            Zero
            descRes
    LRPThere ::
        LookupRecPair modes mIdx descRes ->
        LookupRecPair (m : modes) (Succ mIdx) descRes

-- | Extract the 'Lookup' into @varModesToTTys modes@ for the 'VMRecResult' slot of 'LookupRecPair'.
recPairLookupTTy ::
    LookupRecPair modes mIdx descRes ->
    Lookup (varModesToTTys modes) (Succ (Succ mIdx)) (descToTTy descRes)
recPairLookupTTy LRPHere = LThere (LThere LHere)
recPairLookupTTy (LRPThere rest) = LThere (recPairLookupTTy rest)

-- | Extract the 'Lookup' into @varModesToTTys modes@ for a 'VMNormal' variable.
normalLookupTTy ::
    Lookup modes x (VMNormal desc) ->
    Lookup (varModesToTTys modes) x (descToTTy desc)
normalLookupTTy LHere = LHere
normalLookupTTy (LThere l) = LThere (normalLookupTTy l)

-- | Fragment witness for the alternatives of an ordinary finite-enumeration 'ECase'.
type EnumAltsFrag :: Bool -> Sig -> RoleTable -> SysTSigTable -> List VarMode -> List Entry -> List Expr -> List (List SlotTag) -> SysTTyDesc -> Type
data EnumAltsFrag allowFix sig rt tbl modes g alts ords descR where
    EAFNil :: EnumAltsFrag allowFix sig rt tbl modes g [] [] descR
    EAFCons ::
        Is (ord :: List SlotTag) ->
        AllErasedTags ord ->
        ErasedAltDescOk ord descR altDesc ->
        SystemTFragmentCore allowFix sig rt tbl modes g alt aTy altDesc ->
        EnumAltsFrag allowFix sig rt tbl modes g alts ords descR ->
        EnumAltsFrag allowFix sig rt tbl modes g (alt : alts) (ord : ords) descR

-- | Fragment witness for the alternatives of a retained finite-enumeration 'ECaseR'.
type EnumRAltsFrag :: Bool -> Sig -> RoleTable -> SysTSigTable -> List VarMode -> List Entry -> List Expr -> List (List SlotTag) -> SysTTyDesc -> Type
data EnumRAltsFrag allowFix sig rt tbl modes g alts ords descR where
    ERAFNil :: EnumRAltsFrag allowFix sig rt tbl modes g [] [] descR
    ERAFCons ::
        SystemTFragmentCore allowFix sig rt tbl modes g alt aTy (TDCoArr descR) ->
        EnumRAltsFrag allowFix sig rt tbl modes g alts ords descR ->
        EnumRAltsFrag allowFix sig rt tbl modes g (alt : alts) ([] : ords) descR

{- | Inductive fragment witness parameterized by @allowFix :: Bool@:
  * @allowFix = False@: Layer 1 ('SystemTFragment'), strictly 'EFix'-free over 'LogicalHasType'.
  * @allowFix = True@: Layer 2 ('SystemTExtFragment'), adding strictly primitive-recursive 'Nat'
    recursion ('STF_PrimRecNat', 'STF_PrimRecRNat', 'STF_RecCall').
-}
type SystemTFragmentCore :: Bool -> Sig -> RoleTable -> SysTSigTable -> List VarMode -> List Entry -> Expr -> Ty -> SysTTyDesc -> Type
data SystemTFragmentCore allowFix sig rt tbl modes g e ty desc where
    STF_Var ::
        Is (desc :: SysTTyDesc) ->
        Lookup modes x (VMNormal desc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g (EVar x) ty desc
    STF_Match ::
        SystemTFragmentCore allowFix sig rt tbl modes g (EMatch m) TMatchability TDMatch
    STF_Lam ::
        Is (descA :: SysTTyDesc) ->
        Is (descB :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl (VMNormal descA : modes) (ETerm a : g) body b descB ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ELam tm mp a body) ty (TDArr descA descB)
    STF_LamR ::
        Is (descA :: SysTTyDesc) ->
        Is (descB :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl (VMNormal descA : modes) (ERet a : g) body b descB ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ELamR tm vis mp a body) ty (TDArr descA descB)
    STF_App ::
        Is (descA :: SysTTyDesc) ->
        Is (descB :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g f fTy (TDArr descA descB) ->
        SystemTFragmentCore allowFix sig rt tbl modes g arg aTy descA ->
        SystemTFragmentCore allowFix sig rt tbl modes g (EApp f arg) ty descB
    STF_TLamIdx ::
        Is (descB :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl (VMIrrel : modes) (EType (KTy k) : g) body b descB ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ETLam tm (KTy k) body) ty (TDBox descB)
    STF_TAppIdx ::
        Is (descB :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g f fTy (TDBox descB) ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ETApp f idx) ty descB
    STF_CoLam ::
        Is (descB :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl (VMIrrel : modes) (ECoer t1 t2 : g) body b descB ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECoLam t1 t2 body) ty (TDCoArr descB)
    STF_CoLamR ::
        Is (descB :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl (VMIrrel : modes) (ECoerR t1 t2 : g) body b descB ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECoLamR t1 t2 body) ty (TDCoArrR descB)
    STF_CoApp ::
        Is (descB :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g f fTy (TDCoArr descB) ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECoApp f co) ty descB
    STF_CoAppR ::
        Is (descB :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g f fTy (TDCoArrR descB) ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECoAppR f rco) ty descB
    STF_Cast ::
        skel0 sig rt t1 :~: skel0 sig rt t2 ->
        SystemTFragmentCore allowFix sig rt tbl modes g e t1 desc ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECast e co) t2 desc
    STF_CastR ::
        skel0 sig rt t1 :~: skel0 sig rt t2 ->
        SystemTFragmentCore allowFix sig rt tbl modes g e t1 desc ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECastR e rco) t2 desc
    STF_ConNatZ ::
        Is (d :: Nat) ->
        lookupDeclDesc tbl d :~: Just SDNat ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECon d Zero [] [] [] [] []) ty (TDNat d)
    STF_ConNatS ::
        Is (d :: Nat) ->
        lookupDeclDesc tbl d :~: Just SDNat ->
        SystemTFragmentCore allowFix sig rt tbl modes g e (TCon d) (TDNat d) ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECon d (Succ Zero) [] [TagTm] [] [] [e]) ty (TDNat d)
    STF_ConEnum ::
        Is (d :: Nat) ->
        Is (k :: Nat) ->
        Is (ords :: List (List SlotTag)) ->
        Is (i :: Nat) ->
        Is (ord :: List SlotTag) ->
        lookupDeclDesc tbl d :~: Just (SDEnum k ords) ->
        LTNat i k ->
        Lookup ords i ord ->
        AllErasedTags ord ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECon d i ts ord xs kos []) ty (TDEnum d k ords)
    STF_ConWrap ::
        Is (d :: Nat) ->
        Is (ord :: List SlotTag) ->
        Is (inner :: SysTTyDesc) ->
        lookupDeclDesc tbl d :~: Just (SDWrap ord inner) ->
        OneFieldTags ord ->
        SystemTFragmentCore allowFix sig rt tbl modes g e fTy inner ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECon d Zero ts ord xs kos [e]) ty (TDWrap d ord inner)
    STF_CaseMatch ::
        Is (descR :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g e TMatchability TDMatch ->
        SystemTFragmentCore allowFix sig rt tbl modes g m r descR ->
        SystemTFragmentCore allowFix sig rt tbl modes g u r descR ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECaseMatch e r m u) r descR
    STF_CaseNat ::
        Is (d :: Nat) ->
        Is (descR :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g e eTy (TDNat d) ->
        SystemTFragmentCore allowFix sig rt tbl modes g altZ zTy descR ->
        SystemTFragmentCore allowFix sig rt tbl modes g altS sTy (TDArr (TDNat d) descR) ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECase q e r [altZ, altS]) r descR
    STF_CaseRNat ::
        Is (d :: Nat) ->
        Is (descR :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g e eTy (TDNat d) ->
        SystemTFragmentCore allowFix sig rt tbl modes g altZ zTy (TDCoArr descR) ->
        SystemTFragmentCore allowFix sig rt tbl modes g altS sTy (TDArr (TDNat d) (TDCoArr descR)) ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECaseR q idx e co r [altZ, altS]) r descR
    STF_CaseEnum ::
        Is (d :: Nat) ->
        Is (k :: Nat) ->
        Is (ords :: List (List SlotTag)) ->
        Is (descR :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g e eTy (TDEnum d k ords) ->
        EnumAltsFrag allowFix sig rt tbl modes g alts ords descR ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECase q e r alts) r descR
    STF_CaseREnum ::
        Is (d :: Nat) ->
        Is (k :: Nat) ->
        Is (ords :: List (List SlotTag)) ->
        Is (descR :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g e eTy (TDEnum d k ords) ->
        EnumRAltsFrag allowFix sig rt tbl modes g alts ords descR ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECaseR q idx e co r alts) r descR
    STF_CaseWrap ::
        Is (d :: Nat) ->
        Is (ord :: List SlotTag) ->
        Is (inner :: SysTTyDesc) ->
        Is (descR :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g e eTy (TDWrap d ord inner) ->
        OneFieldTags ord ->
        WrapAltDescOk ord inner descR altDesc ->
        SystemTFragmentCore allowFix sig rt tbl modes g alt altTyW altDesc ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECase q e r [alt]) r descR
    STF_CaseRWrap ::
        Is (d :: Nat) ->
        Is (inner :: SysTTyDesc) ->
        Is (descR :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g e eTy (TDWrap d [TagTm] inner) ->
        SystemTFragmentCore allowFix sig rt tbl modes g alt altTyW (TDArr inner (TDCoArr descR)) ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ECaseR q idx e co r [alt]) r descR
    STF_Let ::
        Is (descA :: SysTTyDesc) ->
        Is (descR :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g e a descA ->
        SystemTFragmentCore allowFix sig rt tbl (VMNormal descA : modes) (ETerm a : g) b r descR ->
        SystemTFragmentCore allowFix sig rt tbl modes g (ELet mp a e b) ty descR
    STF_RecCall ::
        Is (descRes :: SysTTyDesc) ->
        LookupRecPair modes mIdx descRes ->
        SystemTFragmentCore True sig rt tbl modes g (EApp (EVar (Succ (Succ mIdx))) (EVar mIdx)) ty descRes
    STF_PrimRecNat ::
        Is (d :: Nat) ->
        Is (descRes :: SysTTyDesc) ->
        lookupDeclDesc tbl d :~: Just SDNat ->
        SystemTFragmentCore
            True
            sig
            rt
            tbl
            (VMNormal (TDNat d) : VMForbidden : modes)
            (ETerm (TCon d) : ETerm funTy : g)
            altZ
            zTy
            descRes ->
        SystemTFragmentCore
            True
            sig
            rt
            tbl
            (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes)
            (ETerm (TCon d) : ETerm (TCon d) : ETerm funTy : g)
            stepBody
            sTy
            descRes ->
        SystemTFragmentCore
            True
            sig
            rt
            tbl
            modes
            g
            (EFix funTy (ELam tm1 mp1 (TCon d) (ECase q (EVar Zero) resTy [altZ, ELam tm2 mp2 (TCon d) stepBody])))
            funTy
            (TDArr (TDNat d) descRes)
    STF_PrimRecNatLamR ::
        Is (d :: Nat) ->
        Is (descRes :: SysTTyDesc) ->
        lookupDeclDesc tbl d :~: Just SDNat ->
        SystemTFragmentCore
            True
            sig
            rt
            tbl
            (VMNormal (TDNat d) : VMForbidden : modes)
            (ERet (TCon d) : ETerm funTy : g)
            altZ
            zTy
            descRes ->
        SystemTFragmentCore
            True
            sig
            rt
            tbl
            (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes)
            (ERet (TCon d) : ERet (TCon d) : ETerm funTy : g)
            stepBody
            sTy
            descRes ->
        SystemTFragmentCore
            True
            sig
            rt
            tbl
            modes
            g
            (EFix funTy (ELamR tm1 vis mp1 (TCon d) (ECase q (EVar Zero) resTy [altZ, ELamR tm2 vis2 mp2 (TCon d) stepBody])))
            funTy
            (TDArr (TDNat d) descRes)
    STF_PrimRecRNat ::
        Is (d :: Nat) ->
        Is (descRes :: SysTTyDesc) ->
        lookupDeclDesc tbl d :~: Just SDNat ->
        SystemTFragmentCore
            True
            sig
            rt
            tbl
            (VMNormal (TDNat d) : VMForbidden : modes)
            (ERet (TCon d) : ETerm funTy : g)
            altZ
            zTy
            (TDCoArr descRes) ->
        SystemTFragmentCore
            True
            sig
            rt
            tbl
            (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes)
            (ERet (TCon d) : ERet (TCon d) : ETerm funTy : g)
            stepBody
            sTy
            (TDCoArr descRes) ->
        SystemTFragmentCore
            True
            sig
            rt
            tbl
            modes
            g
            (EFix funTy (ELamR tm1 vis mp1 (TCon d) (ECaseR q idx (EVar Zero) co resTy [altZ, ELamR tm2 vis2 mp2 (TCon d) stepBody])))
            funTy
            (TDArr (TDNat d) descRes)

-- | Length alignment between a Dependent Core context and its 'VarMode' list.
type ModesForCtx :: List Entry -> List VarMode -> Type
data ModesForCtx g modes where
    MFCNil :: ModesForCtx [] []
    MFCCons :: ModesForCtx g modes -> ModesForCtx (ent : g) (m : modes)

-- | Layer-1 strictly 'EFix'-free System T fragment witness for @LogicalHasType sig g L0 e ty@.
type SystemTFragment :: Sig -> List Entry -> Expr -> Ty -> Type
data SystemTFragment sig g e ty where
    MkSystemTFragment ::
        foreach (rt :: RoleTable) (tbl :: SysTSigTable) (modes :: List VarMode) (desc :: SysTTyDesc) ->
        ModesForCtx g modes ->
        WfSig sig ->
        LogicalSig sig ->
        LeastRoles sig rt ->
        SysTSigOk sig rt tbl ->
        descToSkel desc :~: skel0 sig rt ty ->
        SystemTFragmentCore False sig rt tbl modes g e ty desc ->
        SystemTFragment sig g e ty

{- | Layer-2 extended System T fragment witness adding strictly primitive-recursive 'Nat'
recursion ('STF_PrimRecNat', 'STF_PrimRecRNat') while still requiring 'LogicalWfSig sig'
and 'SysTSigOk sig rt tbl'.
-}
type SystemTExtFragment :: Sig -> List Entry -> Expr -> Ty -> Type
data SystemTExtFragment sig g e ty where
    MkSystemTExtFragment ::
        foreach (rt :: RoleTable) (tbl :: SysTSigTable) (modes :: List VarMode) (desc :: SysTTyDesc) ->
        ModesForCtx g modes ->
        WfSig sig ->
        LogicalSig sig ->
        LeastRoles sig rt ->
        SysTSigOk sig rt tbl ->
        descToSkel desc :~: skel0 sig rt ty ->
        SystemTFragmentCore True sig rt tbl modes g e ty desc ->
        SystemTExtFragment sig g e ty

embedEnumAlts ::
    EnumAltsFrag False sig rt tbl modes g alts ords descR ->
    EnumAltsFrag True sig rt tbl modes g alts ords descR
embedEnumAlts EAFNil = EAFNil
embedEnumAlts (EAFCons ord aet ead d rest) =
    EAFCons ord aet ead (embedCore d) (embedEnumAlts rest)

embedEnumRAlts ::
    EnumRAltsFrag False sig rt tbl modes g alts ords descR ->
    EnumRAltsFrag True sig rt tbl modes g alts ords descR
embedEnumRAlts ERAFNil = ERAFNil
embedEnumRAlts (ERAFCons d rest) = ERAFCons (embedCore d) (embedEnumRAlts rest)

embedCore ::
    SystemTFragmentCore False sig rt tbl modes g e ty desc ->
    SystemTFragmentCore True sig rt tbl modes g e ty desc
embedCore (STF_Var d l) = STF_Var d l
embedCore STF_Match = STF_Match
embedCore (STF_Lam a b d) = STF_Lam a b (embedCore d)
embedCore (STF_LamR a b d) = STF_LamR a b (embedCore d)
embedCore (STF_App a b df de) = STF_App a b (embedCore df) (embedCore de)
embedCore (STF_TLamIdx b d) = STF_TLamIdx b (embedCore d)
embedCore (STF_TAppIdx b d) = STF_TAppIdx b (embedCore d)
embedCore (STF_CoLam b d) = STF_CoLam b (embedCore d)
embedCore (STF_CoLamR b d) = STF_CoLamR b (embedCore d)
embedCore (STF_CoApp b d) = STF_CoApp b (embedCore d)
embedCore (STF_CoAppR b d) = STF_CoAppR b (embedCore d)
embedCore (STF_Cast eq d) = STF_Cast eq (embedCore d)
embedCore (STF_CastR eq d) = STF_CastR eq (embedCore d)
embedCore (STF_ConNatZ d eq) = STF_ConNatZ d eq
embedCore (STF_ConNatS d eq de) = STF_ConNatS d eq (embedCore de)
embedCore (STF_ConEnum d k ords i ord eq lt lk aet) = STF_ConEnum d k ords i ord eq lt lk aet
embedCore (STF_ConWrap d ord inner eq oft de) = STF_ConWrap d ord inner eq oft (embedCore de)
embedCore (STF_CaseMatch r de dm du) = STF_CaseMatch r (embedCore de) (embedCore dm) (embedCore du)
embedCore (STF_CaseNat d r de dz ds) = STF_CaseNat d r (embedCore de) (embedCore dz) (embedCore ds)
embedCore (STF_CaseRNat d r de dz ds) = STF_CaseRNat d r (embedCore de) (embedCore dz) (embedCore ds)
embedCore (STF_CaseEnum d k ords r de alts) = STF_CaseEnum d k ords r (embedCore de) (embedEnumAlts alts)
embedCore (STF_CaseREnum d k ords r de alts) = STF_CaseREnum d k ords r (embedCore de) (embedEnumRAlts alts)
embedCore (STF_CaseWrap d ord inner r de oft wad alt) = STF_CaseWrap d ord inner r (embedCore de) oft wad (embedCore alt)
embedCore (STF_CaseRWrap d inner r de alt) = STF_CaseRWrap d inner r (embedCore de) (embedCore alt)
embedCore (STF_Let a r de db) = STF_Let a r (embedCore de) (embedCore db)

-- | Every Layer-1 'SystemTFragment' witness embeds directly into Layer-2 'SystemTExtFragment'.
embedLayer1ToExt :: SystemTFragment sig g e ty -> SystemTExtFragment sig g e ty
embedLayer1ToExt (MkSystemTFragment rt tbl modes desc mfc ws ls lr ok eq core) =
    MkSystemTExtFragment rt tbl modes desc mfc ws ls lr ok eq (embedCore core)

--------------------------------------------------------------------------------
-- Section 4: Compiler, runtime adequacy, and verified end-to-end lowering
--------------------------------------------------------------------------------

-- | Closing environment linking aligned System T terms and erased runtime terms by 'VarMode'.
type EnvOk :: List VarMode -> List TTerm -> List RTerm -> Type
data EnvOk modes us rs where
    EnvOkNil :: EnvOk [] [] []
    EnvOkNormal ::
        TRel (descToTTy desc) u u ->
        RAdeq desc u r ->
        EnvOk modes us rs ->
        EnvOk (VMNormal desc : modes) (u : us) (r : rs)
    EnvOkIrrel ::
        TRel TNat u u ->
        EnvOk modes us rs ->
        EnvOk (VMIrrel : modes) (u : us) (r : rs)
    EnvOkForbidden ::
        TRel TNat u u ->
        EnvOk modes us rs ->
        EnvOk (VMForbidden : modes) (u : us) (r : rs)
    EnvOkRecFrame ::
        TRel TNat um um ->
        RAdeq (TDNat d) um rm ->
        TRel TNat uArg uArg ->
        RAdeq (TDNat d) uArg rArg ->
        TRel (descToTTy descRes) uRec uRec ->
        RAdeq descRes uRec (RApp rFix rm) ->
        EnvOk modes us rs ->
        EnvOk
            (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes)
            (um : uArg : uRec : us)
            (rm : rArg : rFix : rs)

envOkToTRel :: EnvOk modes us rs -> EnvTRel (varModesToTTys modes) us us
envOkToTRel EnvOkNil = EnvTRelNil
envOkToTRel (EnvOkNormal tr _ rest) = EnvTRelCons tr (envOkToTRel rest)
envOkToTRel (EnvOkIrrel tr rest) = EnvTRelCons tr (envOkToTRel rest)
envOkToTRel (EnvOkForbidden tr rest) = EnvTRelCons tr (envOkToTRel rest)
envOkToTRel (EnvOkRecFrame trm _ tra _ trr _ rest) =
    EnvTRelCons trm (EnvTRelCons tra (EnvTRelCons trr (envOkToTRel rest)))

data NormalLookupRes desc x us rs where
    MkNormalLookupRes ::
        foreach (rx :: RTerm) ->
        Lookup rs x rx ->
        RAdeq desc (nthTTerm x us) rx ->
        NormalLookupRes desc x us rs

lookupEnvNormal ::
    foreach (x :: Nat) (us :: List TTerm) (rs :: List RTerm) ->
    Lookup modes x (VMNormal desc) ->
    EnvOk modes us rs ->
    NormalLookupRes desc x us rs
lookupEnvNormal x us rs l env = case env of
    EnvOkNil -> case l of {}
    EnvOkNormal _ ad rest -> case unconsList us Refl of
        Is2 _ us' -> case unconsList rs Refl of
            Is2 r rs' -> case l of
                LHere -> MkNormalLookupRes r LHere ad
                LThere l' -> case unSuccNat x Refl of
                    Is x' -> case lookupEnvNormal x' us' rs' l' rest of
                        MkNormalLookupRes rx lk ad' -> MkNormalLookupRes rx (LThere lk) ad'
    EnvOkIrrel _ rest -> case unconsList us Refl of
        Is2 _ us' -> case unconsList rs Refl of
            Is2 _ rs' -> case l of
                LThere l' -> case unSuccNat x Refl of
                    Is x' -> case lookupEnvNormal x' us' rs' l' rest of
                        MkNormalLookupRes rx lk ad' -> MkNormalLookupRes rx (LThere lk) ad'
    EnvOkForbidden _ rest -> case unconsList us Refl of
        Is2 _ us' -> case unconsList rs Refl of
            Is2 _ rs' -> case l of
                LThere l' -> case unSuccNat x Refl of
                    Is x' -> case lookupEnvNormal x' us' rs' l' rest of
                        MkNormalLookupRes rx lk ad' -> MkNormalLookupRes rx (LThere lk) ad'
    EnvOkRecFrame _ adm _ ada _ _ rest -> case unconsList us Refl of
        Is2 _ us1 -> case unconsList us1 Refl of
            Is2 _ us2 -> case unconsList us2 Refl of
                Is2 _ us' -> case unconsList rs Refl of
                    Is2 rm rs1 -> case unconsList rs1 Refl of
                        Is2 rArg rs2 -> case unconsList rs2 Refl of
                            Is2 _ rs' -> case l of
                                LHere -> MkNormalLookupRes rm LHere adm
                                LThere l1 -> case l1 of
                                    LHere -> MkNormalLookupRes rArg (LThere LHere) ada
                                    LThere l2 -> case l2 of
                                        LThere l3 -> case unSuccNat x Refl of
                                            Is x1 -> case unSuccNat x1 Refl of
                                                Is x2 -> case unSuccNat x2 Refl of
                                                    Is x' -> case lookupEnvNormal x' us' rs' l3 rest of
                                                        MkNormalLookupRes rx lk ad' ->
                                                            MkNormalLookupRes rx (LThere (LThere (LThere lk))) ad'

data RecCallLookupRes descRes mIdx us rs where
    MkRecCallLookupRes ::
        foreach (rm :: RTerm) (rFix :: RTerm) ->
        Lookup rs mIdx rm ->
        Lookup rs (Succ (Succ mIdx)) rFix ->
        RAdeq descRes (nthTTerm (Succ (Succ mIdx)) us) (RApp rFix rm) ->
        RecCallLookupRes descRes mIdx us rs

lookupEnvRecCall ::
    foreach (mIdx :: Nat) (us :: List TTerm) (rs :: List RTerm) ->
    LookupRecPair modes mIdx descRes ->
    EnvOk modes us rs ->
    RecCallLookupRes descRes mIdx us rs
lookupEnvRecCall mIdx us rs p env = case env of
    EnvOkNil -> case p of {}
    EnvOkNormal _ _ rest -> case unconsList us Refl of
        Is2 _ us' -> case unconsList rs Refl of
            Is2 _ rs' -> case p of
                LRPHere -> case rest of
                    EnvOkNormal _ _ r2 -> case r2 of {}
                LRPThere p' -> case unSuccNat mIdx Refl of
                    Is m -> case lookupEnvRecCall m us' rs' p' rest of
                        MkRecCallLookupRes rm rFix lm lf ad -> MkRecCallLookupRes rm rFix (LThere lm) (LThere lf) ad
    EnvOkIrrel _ rest -> case unconsList us Refl of
        Is2 _ us' -> case unconsList rs Refl of
            Is2 _ rs' -> case p of
                LRPThere p' -> case unSuccNat mIdx Refl of
                    Is m -> case lookupEnvRecCall m us' rs' p' rest of
                        MkRecCallLookupRes rm rFix lm lf ad -> MkRecCallLookupRes rm rFix (LThere lm) (LThere lf) ad
    EnvOkForbidden _ rest -> case unconsList us Refl of
        Is2 _ us' -> case unconsList rs Refl of
            Is2 _ rs' -> case p of
                LRPThere p' -> case unSuccNat mIdx Refl of
                    Is m -> case lookupEnvRecCall m us' rs' p' rest of
                        MkRecCallLookupRes rm rFix lm lf ad -> MkRecCallLookupRes rm rFix (LThere lm) (LThere lf) ad
    EnvOkRecFrame _ _ _ _ _ adRec rest -> case unconsList us Refl of
        Is2 _ us1 -> case unconsList us1 Refl of
            Is2 _ us2 -> case unconsList us2 Refl of
                Is2 _ us' -> case unconsList rs Refl of
                    Is2 rm rs1 -> case unconsList rs1 Refl of
                        Is2 _ rs2 -> case unconsList rs2 Refl of
                            Is2 rFix rs' -> case p of
                                LRPHere -> MkRecCallLookupRes rm rFix LHere (LThere (LThere LHere)) adRec
                                LRPThere p1 -> case p1 of
                                    LRPThere p2 -> case p2 of
                                        LRPThere p3 -> case unSuccNat mIdx Refl of
                                            Is m1 -> case unSuccNat m1 Refl of
                                                Is m2 -> case unSuccNat m2 Refl of
                                                    Is m -> case lookupEnvRecCall m us' rs' p3 rest of
                                                        MkRecCallLookupRes rm' rFix' lm lf ad ->
                                                            MkRecCallLookupRes rm' rFix' (LThere (LThere (LThere lm))) (LThere (LThere (LThere lf))) ad

-- | Result of compiling an open System T fragment expression with runtime adequacy.
data CompiledOpen modes e desc where
    MkCompiledOpen ::
        foreach (o :: TOpen) ->
        HasTOpen (varModesToTTys modes) o (descToTTy desc) ->
        ( foreach (us :: List TTerm) (rs :: List RTerm) ->
          EnvOk modes us rs ->
          RAdeq desc (substTO us o) (closeR rs (eraseTerm e))
        ) ->
        CompiledOpen modes e desc

-- | Apply 'applyErasedTO' across erased slots of an enum or wrapper alternative.
applyErasedAlt ::
    foreach (ord :: List SlotTag) (descR :: SysTTyDesc) (altDesc :: SysTTyDesc) (o :: TOpen) ->
    ErasedAltDescOk ord descR altDesc ->
    HasTOpen tg o (descToTTy altDesc) ->
    HasTOpen tg (applyErasedTO ord o) (descToTTy descR)
applyErasedAlt [] _ _ _ EADNil h = h
applyErasedAlt (t : ord) descR (TDBox inner) o (EADBox _ rest) h =
    applyErasedAlt ord descR inner (TOApp o TOZ) rest (HTOApp (Is TNat) (Is (descToTTy inner)) h HTOZ)
applyErasedAlt (TagCo : ord) descR (TDCoArr inner) o (EADCo rest) h =
    applyErasedAlt ord descR inner (TOApp o TOZ) rest (HTOApp (Is TNat) (Is (descToTTy inner)) h HTOZ)
applyErasedAlt (TagCo : ord) descR (TDCoArrR inner) o (EADCoR rest) h =
    applyErasedAlt ord descR inner (TOApp o TOZ) rest (HTOApp (Is TNat) (Is (descToTTy inner)) h HTOZ)

applyErasedAdeq ::
    foreach (ord :: List SlotTag) (descR :: SysTTyDesc) (altDesc :: SysTTyDesc) (us :: List TTerm) (o :: TOpen) (r :: RTerm) ->
    ErasedAltDescOk ord descR altDesc ->
    RAdeq altDesc (substTO us o) r ->
    RAdeq descR (substTO us (applyErasedTO ord o)) (rApplyOrd ord r [])
applyErasedAdeq [] _ _ _ _ _ EADNil ad = ad
applyErasedAdeq (t : ord) descR (TDBox inner) us o r (EADBox itb rest) ad = case itb of
    ITB_Ty -> applyErasedAdeq ord descR inner us (TOApp o TOZ) (RUnbox r) rest ad
    ITB_TyK -> applyErasedAdeq ord descR inner us (TOApp o TOZ) (RUnbox r) rest ad
    ITB_TyArr -> applyErasedAdeq ord descR inner us (TOApp o TOZ) (RUnbox r) rest ad
applyErasedAdeq (TagCo : ord) descR (TDCoArr inner) us o r (EADCo rest) ad =
    applyErasedAdeq ord descR inner us (TOApp o TOZ) (RCoApp r) rest ad
applyErasedAdeq (TagCo : ord) descR (TDCoArrR inner) us o r (EADCoR rest) ad =
    applyErasedAdeq ord descR inner us (TOApp o TOZ) (RCoApp r) rest ad

-- | Apply 'applyWrapTO' across erased slots and one runtime field of a wrapper alternative.
applyWrapAlt ::
    foreach (ord :: List SlotTag) (inner :: SysTTyDesc) (descR :: SysTTyDesc) (altDesc :: SysTTyDesc) (oAlt :: TOpen) (oArg :: TOpen) ->
    WrapAltDescOk ord inner descR altDesc ->
    HasTOpen tg oAlt (descToTTy altDesc) ->
    HasTOpen tg oArg (descToTTy inner) ->
    HasTOpen tg (applyWrapTO ord oAlt oArg) (descToTTy descR)
applyWrapAlt (TagTm : post) inner descR (TDArr _ after) oAlt oArg (WADField ead) hAlt hArg =
    applyErasedAlt post descR after (TOApp oAlt oArg) ead (HTOApp (Is (descToTTy inner)) (Is (descToTTy after)) hAlt hArg)
applyWrapAlt (t : rest) inner descR (TDBox body) oAlt oArg (WADBox itb wad) hAlt hArg = case itb of
    ITB_Ty -> applyWrapAlt rest inner descR body (TOApp oAlt TOZ) oArg wad (HTOApp (Is TNat) (Is (descToTTy body)) hAlt HTOZ) hArg
    ITB_TyK -> applyWrapAlt rest inner descR body (TOApp oAlt TOZ) oArg wad (HTOApp (Is TNat) (Is (descToTTy body)) hAlt HTOZ) hArg
    ITB_TyArr -> applyWrapAlt rest inner descR body (TOApp oAlt TOZ) oArg wad (HTOApp (Is TNat) (Is (descToTTy body)) hAlt HTOZ) hArg
applyWrapAlt (TagCo : rest) inner descR (TDCoArr body) oAlt oArg (WADCo wad) hAlt hArg =
    applyWrapAlt rest inner descR body (TOApp oAlt TOZ) oArg wad (HTOApp (Is TNat) (Is (descToTTy body)) hAlt HTOZ) hArg
applyWrapAlt (TagCo : rest) inner descR (TDCoArrR body) oAlt oArg (WADCoR wad) hAlt hArg =
    applyWrapAlt rest inner descR body (TOApp oAlt TOZ) oArg wad (HTOApp (Is TNat) (Is (descToTTy body)) hAlt HTOZ) hArg

applyWrapAdeq ::
    foreach (ord :: List SlotTag) (inner :: SysTTyDesc) (descR :: SysTTyDesc) (altDesc :: SysTTyDesc) (us :: List TTerm) (oAlt :: TOpen) (oArg :: TOpen) (rAlt :: RTerm) (x :: RTerm) ->
    WrapAltDescOk ord inner descR altDesc ->
    TRel (descToTTy inner) (substTO us oArg) (substTO us oArg) ->
    RAdeq inner (substTO us oArg) x ->
    RAdeq altDesc (substTO us oAlt) rAlt ->
    RAdeq descR (substTO us (applyWrapTO ord oAlt oArg)) (rApplyOrd ord rAlt [x])
applyWrapAdeq (TagTm : post) inner descR (TDArr _ after) us oAlt oArg rAlt x (WADField ead) trArg adX adAlt =
    applyErasedAdeq post descR after us (TOApp oAlt oArg) (RApp rAlt x) ead (adAlt (substTO us oArg) x trArg adX)
applyWrapAdeq (t : rest) inner descR (TDBox body) us oAlt oArg rAlt x (WADBox itb wad) trArg adX adAlt = case itb of
    ITB_Ty -> applyWrapAdeq rest inner descR body us (TOApp oAlt TOZ) oArg (RUnbox rAlt) x wad trArg adX adAlt
    ITB_TyK -> applyWrapAdeq rest inner descR body us (TOApp oAlt TOZ) oArg (RUnbox rAlt) x wad trArg adX adAlt
    ITB_TyArr -> applyWrapAdeq rest inner descR body us (TOApp oAlt TOZ) oArg (RUnbox rAlt) x wad trArg adX adAlt
applyWrapAdeq (TagCo : rest) inner descR (TDCoArr body) us oAlt oArg rAlt x (WADCo wad) trArg adX adAlt =
    applyWrapAdeq rest inner descR body us (TOApp oAlt TOZ) oArg (RCoApp rAlt) x wad trArg adX adAlt
applyWrapAdeq (TagCo : rest) inner descR (TDCoArrR body) us oAlt oArg rAlt x (WADCoR wad) trArg adX adAlt =
    applyWrapAdeq rest inner descR body us (TOApp oAlt TOZ) oArg (RCoApp rAlt) x wad trArg adX adAlt

-- | Compiled list of finite-enumeration case branches.
data CompiledBranches modes alts ords descR where
    MkCompiledBranches ::
        foreach (os :: List TOpen) ->
        BranchesTyped (varModesToTTys modes) os (descToTTy descR) ->
        ( foreach (us :: List TTerm) (rs :: List RTerm) ->
          EnvOk modes us rs ->
          BranchesAdeq os (closeRTermsAt Zero rs (eraseTerms alts)) ords us descR
        ) ->
        CompiledBranches modes alts ords descR

data BranchesTyped tg os tR where
    BTNil :: BranchesTyped tg [] tR
    BTCons :: HasTOpen tg o tR -> BranchesTyped tg os tR -> BranchesTyped tg (o : os) tR

data BranchesAdeq os rAlts ords us descR where
    BANil :: BranchesAdeq [] [] [] us descR
    BACons ::
        RAdeq descR (substTO us o) (rApplyOrd ord rAlt []) ->
        BranchesAdeq os rAlts ords us descR ->
        BranchesAdeq (o : os) (rAlt : rAlts) (ord : ords) us descR

data CompiledRBranches modes alts ords descR where
    MkCompiledRBranches ::
        foreach (os :: List TOpen) ->
        BranchesTyped (varModesToTTys modes) os (descToTTy descR) ->
        ( foreach (us :: List TTerm) (rs :: List RTerm) ->
          EnvOk modes us rs ->
          RBranchesAdeq os (closeRTermsAt Zero rs (eraseTerms alts)) ords us descR
        ) ->
        CompiledRBranches modes alts ords descR

data RBranchesAdeq os rAlts ords us descR where
    RBANil :: RBranchesAdeq [] [] [] us descR
    RBACons ::
        RAdeq descR (substTO us o) (RCoApp rAlt) ->
        RBranchesAdeq os rAlts ords us descR ->
        RBranchesAdeq (o : os) (rAlt : rAlts) ([] : ords) us descR

enumSwitch1Typed ::
    foreach (tR :: TTy) (o0 :: TOpen) (os :: List TOpen) ->
    HasTOpen tg o0 tR ->
    BranchesTyped tg os tR ->
    HasTOpen tg (enumSwitchTO1 tR o0 os) (TArr TNat tR)
enumSwitch1Typed _ _ [] h0 BTNil = tKConstOpen (Is TNat) h0
enumSwitch1Typed tR o0 (o1 : rest) h0 (BTCons h1 bRest) =
    HTOApp
        (Is (TArr TNat (TArr tR tR)))
        (Is (TArr TNat tR))
        ( HTOApp
            (Is tR)
            (Is (TArr (TArr TNat (TArr tR tR)) (TArr TNat tR)))
            (HTORec (Is tR))
            h0
        )
        (tSKKOpen TNat tR tR (enumSwitch1Typed tR o1 rest h1 bRest))

enumSwitchTyped ::
    foreach (tR :: TTy) (os :: List TOpen) ->
    BranchesTyped tg os tR ->
    HasTOpen tg (enumSwitchTO tR os) (TArr TNat tR)
enumSwitchTyped tR [] BTNil = tKConstOpen (Is TNat) (zeroOfTOTyped tR)
enumSwitchTyped tR (o0 : rest) (BTCons h0 bRest) = enumSwitch1Typed tR o0 rest h0 bRest

erasedAltDescVal :: foreach (descR :: SysTTyDesc) -> ErasedAltDescOk ord descR altDesc -> Is altDesc
erasedAltDescVal descR EADNil = Is descR
erasedAltDescVal descR (EADBox _ rest) = case erasedAltDescVal descR rest of Is d -> Is (TDBox d)
erasedAltDescVal descR (EADCo rest) = case erasedAltDescVal descR rest of Is d -> Is (TDCoArr d)
erasedAltDescVal descR (EADCoR rest) = case erasedAltDescVal descR rest of Is d -> Is (TDCoArrR d)

wrapAltDescVal :: foreach (inner :: SysTTyDesc) (descR :: SysTTyDesc) -> WrapAltDescOk ord inner descR altDesc -> Is altDesc
wrapAltDescVal inner descR (WADField ead) = case erasedAltDescVal descR ead of Is after -> Is (TDArr inner after)
wrapAltDescVal inner descR (WADBox _ rest) = case wrapAltDescVal inner descR rest of Is d -> Is (TDBox d)
wrapAltDescVal inner descR (WADCo rest) = case wrapAltDescVal inner descR rest of Is d -> Is (TDCoArr d)
wrapAltDescVal inner descR (WADCoR rest) = case wrapAltDescVal inner descR rest of Is d -> Is (TDCoArrR d)

enumSwitch1Adeq ::
    foreach (descR :: SysTTyDesc) (us :: List TTerm) (o0 :: TOpen) (os :: List TOpen) (r0 :: RTerm) (rAlts :: List RTerm) (ord0 :: List SlotTag) (ords :: List (List SlotTag)) (i :: Nat) (uN :: TTerm) (rAlt :: RTerm) (ord :: List SlotTag) ->
    BranchesAdeq (o0 : os) (r0 : rAlts) (ord0 : ords) us descR ->
    Lookup (r0 : rAlts) i rAlt ->
    Lookup (ord0 : ords) i ord ->
    IsNumeral uN i ->
    RAdeq descR (TApp (substTO us (enumSwitchTO1 (descToTTy descR) o0 os)) uN) (rApplyOrd ord rAlt [])
enumSwitch1Adeq descR us o0 os _ rAlts _ ords i uN rAlt ord (BACons ad0 bRest) lkR lkOrd numE =
    case bRest of
        BANil -> case lkR of
            LHere -> case lkOrd of
                LHere ->
                    rAdeqTStepBwd descR (TApp (TApp TK (substTO us o0)) uN) (substTO us o0) (rApplyOrd ord rAlt []) TWStepK ad0
            LThere lkR' -> case lkR' of {}
        BACons _ _ -> case unconsList os Refl of
            Is2 o1 rest -> case unconsList rAlts Refl of
                Is2 r1 rRest -> case unconsList ords Refl of
                    Is2 ord1 ordRest -> case i of
                        Zero -> case lkR of
                            LHere -> case lkOrd of
                                LHere -> case numE of
                                    NumZero stU ->
                                        let sw = substTO us (enumSwitchTO1 (descToTTy descR) o1 rest)
                                         in rAdeqTStepBwd
                                                descR
                                                (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uN)
                                                (substTO us o0)
                                                (rApplyOrd ord rAlt [])
                                                (TWStepRecZ stU)
                                                ad0
                        Succ i' -> case lkR of
                            LThere lkR' -> case lkOrd of
                                LThere lkOrd' -> case numE of
                                    NumSucc stU numM -> case whnfStepsTarget uN stU of
                                        Reveal (TApp TSucc uM) Refl ->
                                            let sw = substTO us (enumSwitchTO1 (descToTTy descR) o1 rest)
                                                ih = enumSwitch1Adeq descR us o1 rest r1 rRest ord1 ordRest i' uM rAlt ord bRest lkR' lkOrd' numM
                                             in rAdeqTStepBwd
                                                    descR
                                                    (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uN)
                                                    (TApp (TApp (TApp (TApp TS (TApp TK TK)) sw) uM) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                    (rApplyOrd ord rAlt [])
                                                    (TWStepRecS stU)
                                                    ( rAdeqTStepBwd
                                                        descR
                                                        (TApp (TApp (TApp (TApp TS (TApp TK TK)) sw) uM) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                        (TApp (TApp (TApp (TApp TK TK) uM) (TApp sw uM)) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                        (rApplyOrd ord rAlt [])
                                                        (TWStepAppL TWStepS)
                                                        ( rAdeqTStepBwd
                                                            descR
                                                            (TApp (TApp (TApp (TApp TK TK) uM) (TApp sw uM)) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                            (TApp (TApp TK (TApp sw uM)) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                            (rApplyOrd ord rAlt [])
                                                            (TWStepAppL (TWStepAppL TWStepK))
                                                            ( rAdeqTStepBwd
                                                                descR
                                                                (TApp (TApp TK (TApp sw uM)) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                                (TApp sw uM)
                                                                (rApplyOrd ord rAlt [])
                                                                TWStepK
                                                                ih
                                                            )
                                                        )
                                                    )
                                        Reveal _ eq -> case eq of {}

enumRSwitch1Adeq ::
    foreach (descR :: SysTTyDesc) (us :: List TTerm) (o0 :: TOpen) (os :: List TOpen) (r0 :: RTerm) (rAlts :: List RTerm) (ords :: List (List SlotTag)) (i :: Nat) (uN :: TTerm) (rAlt :: RTerm) (ord :: List SlotTag) ->
    RBranchesAdeq (o0 : os) (r0 : rAlts) ([] : ords) us descR ->
    Lookup (r0 : rAlts) i rAlt ->
    Lookup ([] : ords) i ord ->
    IsNumeral uN i ->
    RAdeq descR (TApp (substTO us (enumSwitchTO1 (descToTTy descR) o0 os)) uN) (RCoApp (rApplyOrd ord rAlt []))
enumRSwitch1Adeq descR us o0 os _ rAlts ords i uN rAlt ord (RBACons ad0 bRest) lkR lkOrd numE =
    case bRest of
        RBANil -> case lkR of
            LHere -> case lkOrd of
                LHere ->
                    rAdeqTStepBwd descR (TApp (TApp TK (substTO us o0)) uN) (substTO us o0) (RCoApp rAlt) TWStepK ad0
            LThere lkR' -> case lkR' of {}
        RBACons _ _ -> case unconsList os Refl of
            Is2 o1 rest -> case unconsList rAlts Refl of
                Is2 r1 rRest -> case unconsList ords Refl of
                    Is2 _ ordRest -> case i of
                        Zero -> case lkR of
                            LHere -> case lkOrd of
                                LHere -> case numE of
                                    NumZero stU ->
                                        let sw = substTO us (enumSwitchTO1 (descToTTy descR) o1 rest)
                                         in rAdeqTStepBwd
                                                descR
                                                (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uN)
                                                (substTO us o0)
                                                (RCoApp rAlt)
                                                (TWStepRecZ stU)
                                                ad0
                        Succ i' -> case lkR of
                            LThere lkR' -> case lkOrd of
                                LThere lkOrd' -> case numE of
                                    NumSucc stU numM -> case whnfStepsTarget uN stU of
                                        Reveal (TApp TSucc uM) Refl ->
                                            let sw = substTO us (enumSwitchTO1 (descToTTy descR) o1 rest)
                                                ih = enumRSwitch1Adeq descR us o1 rest r1 rRest ordRest i' uM rAlt ord bRest lkR' lkOrd' numM
                                             in rAdeqTStepBwd
                                                    descR
                                                    (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uN)
                                                    (TApp (TApp (TApp (TApp TS (TApp TK TK)) sw) uM) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                    (RCoApp (rApplyOrd ord rAlt []))
                                                    (TWStepRecS stU)
                                                    ( rAdeqTStepBwd
                                                        descR
                                                        (TApp (TApp (TApp (TApp TS (TApp TK TK)) sw) uM) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                        (TApp (TApp (TApp (TApp TK TK) uM) (TApp sw uM)) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                        (RCoApp (rApplyOrd ord rAlt []))
                                                        (TWStepAppL TWStepS)
                                                        ( rAdeqTStepBwd
                                                            descR
                                                            (TApp (TApp (TApp (TApp TK TK) uM) (TApp sw uM)) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                            (TApp (TApp TK (TApp sw uM)) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                            (RCoApp (rApplyOrd ord rAlt []))
                                                            (TWStepAppL (TWStepAppL TWStepK))
                                                            ( rAdeqTStepBwd
                                                                descR
                                                                (TApp (TApp TK (TApp sw uM)) (TApp (TApp (TApp TRec (substTO us o0)) (TApp (TApp TS (TApp TK TK)) sw)) uM))
                                                                (TApp sw uM)
                                                                (RCoApp (rApplyOrd ord rAlt []))
                                                                TWStepK
                                                                ih
                                                            )
                                                        )
                                                    )
                                        Reveal _ eq -> case eq of {}

data LookupAtR rAlts i where
    MkLookupAtR :: foreach (rAlt :: RTerm) -> Lookup rAlts i rAlt -> LookupAtR rAlts i

lookupByOrds ::
    foreach (rAlts :: List RTerm) (ords :: List (List SlotTag)) (i :: Nat) ->
    BranchesAdeq os rAlts ords us descR ->
    Lookup ords i ord ->
    LookupAtR rAlts i
lookupByOrds (r : _) (_ : _) Zero (BACons _ _) LHere = MkLookupAtR r LHere
lookupByOrds (_ : rs) (_ : os) (Succ i) (BACons _ rest) (LThere l) =
    case lookupByOrds rs os i rest l of
        MkLookupAtR rAlt lk -> MkLookupAtR rAlt (LThere lk)
lookupByOrds [] [] _ BANil l = case l of {}

lookupByROrds ::
    foreach (rAlts :: List RTerm) (ords :: List (List SlotTag)) (i :: Nat) ->
    RBranchesAdeq os rAlts ords us descR ->
    Lookup ords i ord ->
    LookupAtR rAlts i
lookupByROrds (r : _) (_ : _) Zero (RBACons _ _) LHere = MkLookupAtR r LHere
lookupByROrds (_ : rs) (_ : os) (Succ i) (RBACons _ rest) (LThere l) =
    case lookupByROrds rs os i rest l of
        MkLookupAtR rAlt lk -> MkLookupAtR rAlt (LThere lk)
lookupByROrds [] [] _ RBANil l = case l of {}

mkRAdeqArr ::
    foreach (descA :: SysTTyDesc) (descB :: SysTTyDesc) (u :: TTerm) (r :: RTerm) ->
    ( foreach (ux :: TTerm) (rx :: RTerm) ->
      TRel (descToTTy descA) ux ux ->
      RAdeq descA ux rx ->
      RAdeq descB (TApp u ux) (RApp r rx)
    ) ->
    RAdeq (TDArr descA descB) u r
mkRAdeqArr _ _ _ _ f = f

compileEnumAlts ::
    foreach (modes :: List VarMode) (alts :: List Expr) (ords :: List (List SlotTag)) (descR :: SysTTyDesc) ->
    EnumAltsFrag allowFix sig rt tbl modes g alts ords descR ->
    CompiledBranches modes alts ords descR
compileEnumAlts _ [] [] _ EAFNil = MkCompiledBranches [] BTNil (\_ _ _ -> BANil)
compileEnumAlts modes (alt : alts) (ord : ords) descR (EAFCons _ _ ead dAlt rest) =
    case erasedAltDescVal descR ead of
        Is altDesc -> case compileOpen modes alt dAlt of
            MkCompiledOpen oAlt hAlt adAlt -> case compileEnumAlts modes alts ords descR rest of
                MkCompiledBranches os bTyped bAdeq ->
                    MkCompiledBranches
                        (applyErasedTO ord oAlt : os)
                        (BTCons (applyErasedAlt ord descR altDesc oAlt ead hAlt) bTyped)
                        ( \us rs env ->
                            BACons
                                (applyErasedAdeq ord descR altDesc us oAlt (closeR rs (eraseTerm alt)) ead (adAlt us rs env))
                                (bAdeq us rs env)
                        )

compileEnumRAlts ::
    foreach (modes :: List VarMode) (alts :: List Expr) (ords :: List (List SlotTag)) (descR :: SysTTyDesc) ->
    EnumRAltsFrag allowFix sig rt tbl modes g alts ords descR ->
    CompiledRBranches modes alts ords descR
compileEnumRAlts _ [] [] _ ERAFNil = MkCompiledRBranches [] BTNil (\_ _ _ -> RBANil)
compileEnumRAlts modes (alt : alts) ([] : ords) descR (ERAFCons dAlt rest) =
    case compileOpen modes alt dAlt of
        MkCompiledOpen oAlt hAlt adAlt -> case compileEnumRAlts modes alts ords descR rest of
            MkCompiledRBranches os bTyped bAdeq ->
                MkCompiledRBranches
                    (TOApp oAlt TOZ : os)
                    (BTCons (HTOApp (Is TNat) (Is (descToTTy descR)) hAlt HTOZ) bTyped)
                    ( \us rs env ->
                        RBACons
                            (adAlt us rs env)
                            (bAdeq us rs env)
                    )

-- | Helper reducing 'recStepTO' plus 3 'tRelAbsTO' steps in primitive recursion.
transferRecAdapter ::
    foreach (tg :: List TTy) (descRes :: SysTTyDesc) (us :: List TTerm) (oStep :: TOpen) (um :: TTerm) (uRec :: TTerm) (rTarget :: RTerm) ->
    HasTOpen (TNat : TNat : descToTTy descRes : tg) oStep (descToTTy descRes) ->
    EnvTRel tg us us ->
    TRel TNat um um ->
    TRel (descToTTy descRes) uRec uRec ->
    RAdeq descRes (substTO (um : TApp TSucc um : uRec : us) oStep) rTarget ->
    RAdeq
        descRes
        (TApp (TApp (substTO us (recStepTO (absTO (absTO (absTO oStep))))) um) uRec)
        rTarget
transferRecAdapter tg descRes us oStep um uRec rTarget hStep envT trM trRec adBody =
    let tRes = descToTTy descRes
        h1 = absTOTyped oStep (Is TNat) hStep
        h2 = absTOTyped (absTO oStep) (Is TNat) h1
        h3 = absTOTyped (absTO (absTO oStep)) (Is tRes) h2
        uH = substTO us (absTO (absTO (absTO oStep)))
        trH = fundTRelOpen tg (absTO (absTO (absTO oStep))) (TArr tRes (TArr TNat (TArr TNat tRes))) us us h3 envT
        uArg = TApp TSucc um
        trArg = tRelSucc um um trM
        ad1 =
            tRelTransfer
                descRes
                (TApp (substTO (uArg : uRec : us) (absTO oStep)) um)
                (substTO (um : uArg : uRec : us) oStep)
                rTarget
                (tRelAbsTO oStep (uArg : uRec : us) (uArg : uRec : us) um um (Is TNat) hStep (EnvTRelCons trArg (EnvTRelCons trRec envT)) trM)
                adBody
        ad2 =
            tRelTransfer
                descRes
                (TApp (TApp (substTO (uRec : us) (absTO (absTO oStep))) uArg) um)
                (TApp (substTO (uArg : uRec : us) (absTO oStep)) um)
                rTarget
                (tRelAbsTO (absTO oStep) (uRec : us) (uRec : us) uArg uArg (Is TNat) h1 (EnvTRelCons trRec envT) trArg um um trM)
                ad1
        ad3 =
            tRelTransfer
                descRes
                (TApp (TApp (TApp uH uRec) uArg) um)
                (TApp (TApp (substTO (uRec : us) (absTO (absTO oStep))) uArg) um)
                rTarget
                (tRelAbsTO (absTO (absTO oStep)) us us uRec uRec (Is tRes) h2 envT trRec uArg uArg trArg um um trM)
                ad2
        uSks = TApp (TApp TS (TApp TK TK)) TSucc
        u2 = TApp (TApp TS (TApp TK (TApp TS uH))) uSks
        u5 = TApp (TApp TS (TApp TK TS)) u2
        uStep = TApp (TApp TS u5) TK
        a1 = TApp (TApp uSks um) uRec
        a1b = TApp (TApp (TApp (TApp TK TK) um) uArg) uRec
        a1c = TApp (TApp TK uArg) uRec
        trArg1 =
            tRelStepL
                TNat
                a1
                a1b
                uArg
                (TWStepAppL TWStepS)
                ( tRelStepL
                    TNat
                    a1b
                    a1c
                    uArg
                    (TWStepAppL (TWStepAppL TWStepK))
                    (tRelStepL TNat a1c uArg uArg TWStepK trArg)
                )
        a2 = TApp (TApp TK um) uRec
        trArg2 = tRelStepL TNat a2 um um TWStepK trM
        uI = TApp (TApp (TApp uH uRec) a1) a2
        uG = TApp (TApp (TApp (TApp TS uH) (TApp uSks um)) uRec) a2
        uF = TApp (TApp (TApp (TApp (TApp TK (TApp TS uH)) um) (TApp uSks um)) uRec) a2
        uE = TApp (TApp (TApp u2 um) uRec) a2
        uD = TApp (TApp (TApp TS (TApp u2 um)) (TApp TK um)) uRec
        uC = TApp (TApp (TApp (TApp (TApp TK TS) um) (TApp u2 um)) (TApp TK um)) uRec
        uB = TApp (TApp (TApp u5 um) (TApp TK um)) uRec
        uA = TApp (TApp uStep um) uRec
        adI = tRelTransfer descRes uI (TApp (TApp (TApp uH uRec) uArg) um) rTarget (trH uRec uRec trRec a1 uArg trArg1 a2 um trArg2) ad3
     in rAdeqTStepBwd
            descRes
            uA
            uB
            rTarget
            (TWStepAppL TWStepS)
            ( rAdeqTStepBwd
                descRes
                uB
                uC
                rTarget
                (TWStepAppL (TWStepAppL TWStepS))
                ( rAdeqTStepBwd
                    descRes
                    uC
                    uD
                    rTarget
                    (TWStepAppL (TWStepAppL (TWStepAppL TWStepK)))
                    ( rAdeqTStepBwd
                        descRes
                        uD
                        uE
                        rTarget
                        TWStepS
                        ( rAdeqTStepBwd
                            descRes
                            uE
                            uF
                            rTarget
                            (TWStepAppL (TWStepAppL TWStepS))
                            ( rAdeqTStepBwd
                                descRes
                                uF
                                uG
                                rTarget
                                (TWStepAppL (TWStepAppL (TWStepAppL TWStepK)))
                                (rAdeqTStepBwd descRes uG uI rTarget (TWStepAppL TWStepS) adI)
                            )
                        )
                    )
                )
            )

-- | Optimized wrapper around 'transferRecAdapter' matching 'recStepOptTO'.
transferRecAdapterOpt ::
    foreach (tg :: List TTy) (descRes :: SysTTyDesc) (us :: List TTerm) (oStep :: TOpen) (um :: TTerm) (uRec :: TTerm) (rTarget :: RTerm) ->
    HasTOpen (TNat : TNat : descToTTy descRes : tg) oStep (descToTTy descRes) ->
    EnvTRel tg us us ->
    TRel TNat um um ->
    TRel (descToTTy descRes) uRec uRec ->
    RAdeq descRes (substTO (um : TApp TSucc um : uRec : us) oStep) rTarget ->
    RAdeq
        descRes
        (TApp (TApp (substTO us (recStepOptTO oStep)) um) uRec)
        rTarget
transferRecAdapterOpt tg descRes us oStep um uRec rTarget hStep envT trM trRec adBody =
    let fallback = transferRecAdapter tg descRes us oStep um uRec rTarget hStep envT trM trRec adBody
     in case inspectVal (dropZeroTO oStep) of
            Reveal Nothing Refl -> fallback
            Reveal (Just o1) Refl -> case inspectVal (dropZeroTO o1) of
                Reveal Nothing Refl -> fallback
                Reveal (Just o2) Refl ->
                    case substTODropZero oStep o1 um (TApp TSucc um : uRec : us) Refl of
                        Refl -> case substTODropZero o1 o2 (TApp TSucc um) (uRec : us) Refl of
                            Refl ->
                                let h2 = dropZeroTOTyped o1 o2 Refl (dropZeroTOTyped oStep o1 Refl hStep)
                                 in rAdeqTStepBwd
                                        descRes
                                        (TApp (TApp (TApp TK (substTO us (absTO o2))) um) uRec)
                                        (TApp (substTO us (absTO o2)) uRec)
                                        rTarget
                                        (TWStepAppL TWStepK)
                                        ( tRelTransfer
                                            descRes
                                            (TApp (substTO us (absTO o2)) uRec)
                                            (substTO (uRec : us) o2)
                                            rTarget
                                            (tRelAbsTO o2 us us uRec uRec (Is (descToTTy descRes)) h2 envT trRec)
                                            adBody
                                        )

-- | Helper chaining 2 'tRelAbsTO' + 'tRelTransfer' steps for the base case of primitive recursion.
transferPrimRecBase ::
    forall tg.
    foreach (descBase :: SysTTyDesc) (us :: List TTerm) (oZ :: TOpen) (rTarget :: RTerm) ->
    HasTOpen (TNat : TNat : tg) oZ (descToTTy descBase) ->
    EnvTRel tg us us ->
    RAdeq descBase (substTO (TZ : TZ : us) oZ) rTarget ->
    RAdeq descBase (TApp (TApp (substTO us (absTO (absTO oZ))) TZ) TZ) rTarget
transferPrimRecBase descBase us oZ rTarget hZ envT adBody =
    let h1 = absTOTyped oZ (Is TNat) hZ
        ad1 =
            tRelTransfer
                descBase
                (TApp (substTO (TZ : us) (absTO oZ)) TZ)
                (substTO (TZ : TZ : us) oZ)
                rTarget
                (tRelAbsTO oZ (TZ : us) (TZ : us) TZ TZ (Is TNat) hZ (EnvTRelCons tRelZ envT) tRelZ)
                adBody
     in tRelTransfer
            descBase
            (TApp (TApp (substTO us (absTO (absTO oZ))) TZ) TZ)
            (TApp (substTO (TZ : us) (absTO oZ)) TZ)
            rTarget
            (tRelAbsTO (absTO oZ) us us TZ TZ (Is TNat) h1 envT tRelZ TZ TZ tRelZ)
            ad1

-- | Optimized wrapper around 'transferPrimRecBase' matching 'drop2ZTO'.
transferPrimRecBaseOpt ::
    forall tg.
    foreach (descBase :: SysTTyDesc) (us :: List TTerm) (oZ :: TOpen) (rTarget :: RTerm) ->
    HasTOpen (TNat : TNat : tg) oZ (descToTTy descBase) ->
    EnvTRel tg us us ->
    RAdeq descBase (substTO (TZ : TZ : us) oZ) rTarget ->
    RAdeq descBase (substTO us (drop2ZTO oZ)) rTarget
transferPrimRecBaseOpt descBase us oZ rTarget hZ envT adBody =
    let fallback = transferPrimRecBase descBase us oZ rTarget hZ envT adBody
     in case inspectVal (dropZeroTO oZ) of
            Reveal Nothing Refl -> fallback
            Reveal (Just o1) Refl -> case inspectVal (dropZeroTO o1) of
                Reveal Nothing Refl -> fallback
                Reveal (Just o2) Refl ->
                    case substTODropZero oZ o1 TZ (TZ : us) Refl of
                        Refl -> case substTODropZero o1 o2 TZ us Refl of
                            Refl -> adBody

-- | Shared adequacy loop for ordinary primitive recursion ('STF_PrimRecNat' and 'STF_PrimRecNatLamR').
primRecNatLoop ::
    foreach (modes :: List VarMode) (d :: Nat) (descRes :: SysTTyDesc) (us :: List TTerm) (rs :: List RTerm) (oZ :: TOpen) (oStep :: TOpen) (altZ :: Expr) (stepBody :: Expr) (k :: Nat) (uN :: TTerm) (rN :: RTerm) ->
    HasTOpen (TNat : TNat : varModesToTTys modes) oZ (descToTTy descRes) ->
    HasTOpen (TNat : TNat : descToTTy descRes : varModesToTTys modes) oStep (descToTTy descRes) ->
    ( foreach (us1 :: List TTerm) (rs1 :: List RTerm) ->
      EnvOk (VMNormal (TDNat d) : VMForbidden : modes) us1 rs1 ->
      RAdeq descRes (substTO us1 oZ) (closeR rs1 (eraseTerm altZ))
    ) ->
    ( foreach (us1 :: List TTerm) (rs1 :: List RTerm) ->
      EnvOk (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes) us1 rs1 ->
      RAdeq descRes (substTO us1 oStep) (closeR rs1 (eraseTerm stepBody))
    ) ->
    EnvOk modes us rs ->
    IsNumeral uN k ->
    RIsNumeral d rN k ->
    RAdeq
        descRes
        (TApp (TApp (TApp TRec (substTO us (drop2ZTO oZ))) (substTO us (recStepOptTO oStep))) uN)
        (RApp (closeR rs (RFix (RLam (RCase (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)])))) rN)
primRecNatLoop modes d descRes us rs oZ oStep altZ stepBody k uN rN hZ hStep adZ adStep env numU rNum =
    case (numU, rNum) of
        (NumZero stU, RNumZero stR) ->
            let bodyC = RCase (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)]
                bodyR = RLam bodyC
                rFix = closeR rs (RFix bodyR)
                envT = envOkToTRel env
                uBase = substTO us (drop2ZTO oZ)
                uStep = substTO us (recStepOptTO oStep)
                rTarget = closeR (rN : rFix : rs) (eraseTerm altZ)
                adBase =
                    transferPrimRecBaseOpt
                        descRes
                        us
                        oZ
                        rTarget
                        hZ
                        envT
                        (adZ (TZ : TZ : us) (rN : rFix : rs) (EnvOkNormal tRelZ (MkNatAdeq (Is Zero) (NumZero TWStepsRefl) (RNumZero stR)) (EnvOkForbidden tRelZ env)))
                rPath :: RStepsTo (RApp rFix rN) (closeR (rN : rFix : rs) (eraseTerm altZ))
                rPath =
                    case closeRFix Zero rs bodyR of
                        Refl -> case closeRLam (Succ Zero) rs bodyC of
                            Refl -> case closeRCase (Succ (Succ Zero)) rs (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)] of
                                Refl -> case closeRAtAbove (Succ (Succ Zero)) rs Zero ltZeroSucc of
                                    Refl ->
                                        StarStep
                                            (RSAppL RSFix)
                                            ( StarStep
                                                RSBeta
                                                ( starTrans
                                                    (rStepsCaseScrut stR)
                                                    (starSingle (RSCase ReadyEnd LHere))
                                                )
                                            )
             in rAdeqTStepBwd
                    descRes
                    (TApp (TApp (TApp TRec uBase) uStep) uN)
                    uBase
                    (RApp rFix rN)
                    (TWStepRecZ stU)
                    (rAdeqRStepsBwd descRes uBase (RApp rFix rN) rTarget rPath adBase)
        (NumSucc stU numM, RNumSucc (Is rM) stR rNumM) ->
            case k of
                Succ k' -> case whnfStepsTarget uN stU of
                    Reveal (TApp TSucc uM) Refl ->
                        let bodyC = RCase (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)]
                            bodyR = RLam bodyC
                            rFix = closeR rs (RFix bodyR)
                            envT = envOkToTRel env
                            uBase = substTO us (drop2ZTO oZ)
                            uStep = substTO us (recStepOptTO oStep)
                            uRec = TApp (TApp (TApp TRec uBase) uStep) uM
                            trM = MkEqNat (Is k') numM numM
                            trArg = tRelSucc uM uM trM
                            tRes = descToTTy descRes
                            hZClosed = drop2ZTyped oZ (Is tRes) hZ
                            hStepFn = recStepOptTyped oStep (Is tRes) hStep
                            trBase = fundTRelOpen (varModesToTTys modes) (drop2ZTO oZ) tRes us us hZClosed envT
                            trStepFn = fundTRelOpen (varModesToTTys modes) (recStepOptTO oStep) (TArr TNat (TArr tRes tRes)) us us hStepFn envT
                            trRec = tRelRec tRes uBase uBase trBase uStep uStep trStepFn uM uM trM
                            ih = primRecNatLoop modes d descRes us rs oZ oStep altZ stepBody k' uM rM hZ hStep adZ adStep env numM rNumM
                            rTarget = closeR (rM : rN : rFix : rs) (eraseTerm stepBody)
                            adBody =
                                adStep
                                    (uM : TApp TSucc uM : uRec : us)
                                    (rM : rN : rFix : rs)
                                    ( EnvOkRecFrame
                                        trM
                                        (MkNatAdeq (Is k') numM rNumM)
                                        trArg
                                        (MkNatAdeq (Is (Succ k')) (NumSucc TWStepsRefl numM) (RNumSucc (Is rM) stR rNumM))
                                        trRec
                                        ih
                                        env
                                    )
                            adAdapted = transferRecAdapterOpt (varModesToTTys modes) descRes us oStep uM uRec rTarget hStep envT trM trRec adBody
                            rPath :: RStepsTo (RApp rFix rN) (closeR (rM : rN : rFix : rs) (eraseTerm stepBody))
                            rPath =
                                case closeRFix Zero rs bodyR of
                                    Refl -> case closeRLam (Succ Zero) rs bodyC of
                                        Refl -> case closeRCase (Succ (Succ Zero)) rs (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)] of
                                            Refl -> case closeRAtAbove (Succ (Succ Zero)) rs Zero ltZeroSucc of
                                                Refl -> case closeRLam (Succ (Succ Zero)) rs (eraseTerm stepBody) of
                                                    Refl ->
                                                        StarStep
                                                            (RSAppL RSFix)
                                                            ( StarStep
                                                                RSBeta
                                                                ( starTrans
                                                                    (rStepsCaseScrut stR)
                                                                    ( StarStep
                                                                        (RSCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere))
                                                                        (starSingle RSBeta)
                                                                    )
                                                                )
                                                            )
                         in rAdeqTStepBwd
                                descRes
                                (TApp (TApp (TApp TRec uBase) uStep) uN)
                                (TApp (TApp uStep uM) uRec)
                                (RApp rFix rN)
                                (TWStepRecS stU)
                                (rAdeqRStepsBwd descRes (TApp (TApp uStep uM) uRec) (RApp rFix rN) rTarget rPath adAdapted)
                    Reveal _ eq -> case eq of {}

-- | Adequacy loop for retained primitive recursion ('STF_PrimRecRNat', covering @DepTag.deep@).
primRecRNatLoop ::
    foreach (modes :: List VarMode) (d :: Nat) (descRes :: SysTTyDesc) (us :: List TTerm) (rs :: List RTerm) (oZ :: TOpen) (oStep :: TOpen) (altZ :: Expr) (stepBody :: Expr) (k :: Nat) (uN :: TTerm) (rN :: RTerm) ->
    HasTOpen (TNat : TNat : varModesToTTys modes) oZ (TArr TNat (descToTTy descRes)) ->
    HasTOpen (TNat : TNat : descToTTy descRes : varModesToTTys modes) oStep (TArr TNat (descToTTy descRes)) ->
    ( foreach (us1 :: List TTerm) (rs1 :: List RTerm) ->
      EnvOk (VMNormal (TDNat d) : VMForbidden : modes) us1 rs1 ->
      RAdeq (TDCoArr descRes) (substTO us1 oZ) (closeR rs1 (eraseTerm altZ))
    ) ->
    ( foreach (us1 :: List TTerm) (rs1 :: List RTerm) ->
      EnvOk (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes) us1 rs1 ->
      RAdeq (TDCoArr descRes) (substTO us1 oStep) (closeR rs1 (eraseTerm stepBody))
    ) ->
    EnvOk modes us rs ->
    IsNumeral uN k ->
    RIsNumeral d rN k ->
    RAdeq
        descRes
        (TApp (TApp (TApp TRec (substTO us (appZOpt (drop2ZTO oZ)))) (substTO us (recStepOptTO (appZOpt oStep)))) uN)
        (RApp (closeR rs (RFix (RLam (RCaseR (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)])))) rN)
primRecRNatLoop modes d descRes us rs oZ oStep altZ stepBody k uN rN hZ hStep adZ adStep env numU rNum =
    case (numU, rNum) of
        (NumZero stU, RNumZero stR) ->
            let bodyC = RCaseR (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)]
                bodyR = RLam bodyC
                rFix = closeR rs (RFix bodyR)
                envT = envOkToTRel env
                tRes = descToTTy descRes
                oZClosed = drop2ZTO oZ
                hZClosed = drop2ZTyped oZ (Is (TArr TNat tRes)) hZ
                uBase = substTO us (appZOpt oZClosed)
                uStep = substTO us (recStepOptTO (appZOpt oStep))
                rAltZ = closeR (rN : rFix : rs) (eraseTerm altZ)
                adBase0 :: RAdeq (TDCoArr descRes) (substTO us oZClosed) rAltZ
                adBase0 =
                    transferPrimRecBaseOpt
                        (TDCoArr descRes)
                        us
                        oZ
                        rAltZ
                        hZ
                        envT
                        (adZ (TZ : TZ : us) (rN : rFix : rs) (EnvOkNormal tRelZ (MkNatAdeq (Is Zero) (NumZero TWStepsRefl) (RNumZero stR)) (EnvOkForbidden tRelZ env)))
                adBase :: RAdeq descRes uBase (RCoApp rAltZ)
                adBase =
                    tRelTransfer
                        descRes
                        uBase
                        (TApp (substTO us oZClosed) TZ)
                        (RCoApp rAltZ)
                        (tRelAppZOpt oZClosed us us (Is tRes) hZClosed envT)
                        adBase0
                rPath :: RStepsTo (RApp rFix rN) (RCoApp (closeR (rN : rFix : rs) (eraseTerm altZ)))
                rPath =
                    case closeRFix Zero rs bodyR of
                        Refl -> case closeRLam (Succ Zero) rs bodyC of
                            Refl -> case closeRCaseR (Succ (Succ Zero)) rs (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)] of
                                Refl -> case closeRAtAbove (Succ (Succ Zero)) rs Zero ltZeroSucc of
                                    Refl ->
                                        StarStep
                                            (RSAppL RSFix)
                                            ( StarStep
                                                RSBeta
                                                ( starTrans
                                                    (rStepsCaseRScrut stR)
                                                    (starSingle (RSCaseR ReadyEnd LHere))
                                                )
                                            )
             in rAdeqTStepBwd
                    descRes
                    (TApp (TApp (TApp TRec uBase) uStep) uN)
                    uBase
                    (RApp rFix rN)
                    (TWStepRecZ stU)
                    (rAdeqRStepsBwd descRes uBase (RApp rFix rN) (RCoApp rAltZ) rPath adBase)
        (NumSucc stU numM, RNumSucc (Is rM) stR rNumM) ->
            case k of
                Succ k' -> case whnfStepsTarget uN stU of
                    Reveal (TApp TSucc uM) Refl ->
                        let bodyC = RCaseR (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)]
                            bodyR = RLam bodyC
                            rFix = closeR rs (RFix bodyR)
                            envT = envOkToTRel env
                            tRes = descToTTy descRes
                            oBase = appZOpt (drop2ZTO oZ)
                            oStepZ = appZOpt oStep
                            hZClosed = appZOptTyped (drop2ZTO oZ) (Is tRes) (drop2ZTyped oZ (Is (TArr TNat tRes)) hZ)
                            hStepZ = appZOptTyped oStep (Is tRes) hStep
                            hStepFn = recStepOptTyped oStepZ (Is tRes) hStepZ
                            uBase = substTO us oBase
                            uStep = substTO us (recStepOptTO oStepZ)
                            uRec = TApp (TApp (TApp TRec uBase) uStep) uM
                            trM = MkEqNat (Is k') numM numM
                            trArg = tRelSucc uM uM trM
                            trBase = fundTRelOpen (varModesToTTys modes) oBase tRes us us hZClosed envT
                            trStepFn = fundTRelOpen (varModesToTTys modes) (recStepOptTO oStepZ) (TArr TNat (TArr tRes tRes)) us us hStepFn envT
                            trRec = tRelRec tRes uBase uBase trBase uStep uStep trStepFn uM uM trM
                            ih = primRecRNatLoop modes d descRes us rs oZ oStep altZ stepBody k' uM rM hZ hStep adZ adStep env numM rNumM
                            rTarget = RCoApp (closeR (rM : rN : rFix : rs) (eraseTerm stepBody))
                            usStep = uM : TApp TSucc uM : uRec : us
                            adBody0 =
                                adStep
                                    usStep
                                    (rM : rN : rFix : rs)
                                    ( EnvOkRecFrame
                                        trM
                                        (MkNatAdeq (Is k') numM rNumM)
                                        trArg
                                        (MkNatAdeq (Is (Succ k')) (NumSucc TWStepsRefl numM) (RNumSucc (Is rM) stR rNumM))
                                        trRec
                                        ih
                                        env
                                    )
                            adBody =
                                tRelTransfer
                                    descRes
                                    (substTO usStep oStepZ)
                                    (TApp (substTO usStep oStep) TZ)
                                    rTarget
                                    (tRelAppZOpt oStep usStep usStep (Is tRes) hStep (EnvTRelCons trM (EnvTRelCons trArg (EnvTRelCons trRec envT))))
                                    adBody0
                            adAdapted = transferRecAdapterOpt (varModesToTTys modes) descRes us oStepZ uM uRec rTarget hStepZ envT trM trRec adBody
                            rPath :: RStepsTo (RApp rFix rN) (RCoApp (closeR (rM : rN : rFix : rs) (eraseTerm stepBody)))
                            rPath =
                                case closeRFix Zero rs bodyR of
                                    Refl -> case closeRLam (Succ Zero) rs bodyC of
                                        Refl -> case closeRCaseR (Succ (Succ Zero)) rs (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)] of
                                            Refl -> case closeRAtAbove (Succ (Succ Zero)) rs Zero ltZeroSucc of
                                                Refl -> case closeRLam (Succ (Succ Zero)) rs (eraseTerm stepBody) of
                                                    Refl ->
                                                        StarStep
                                                            (RSAppL RSFix)
                                                            ( StarStep
                                                                RSBeta
                                                                ( starTrans
                                                                    (rStepsCaseRScrut stR)
                                                                    ( StarStep
                                                                        (RSCaseR (ReadyLazy LazyTm ReadyEnd) (LThere LHere))
                                                                        (starSingle (RSCoAppCong RSBeta))
                                                                    )
                                                                )
                                                            )
                         in rAdeqTStepBwd
                                descRes
                                (TApp (TApp (TApp TRec uBase) uStep) uN)
                                (TApp (TApp uStep uM) uRec)
                                (RApp rFix rN)
                                (TWStepRecS stU)
                                (rAdeqRStepsBwd descRes (TApp (TApp uStep uM) uRec) (RApp rFix rN) rTarget rPath adAdapted)
                    Reveal _ eq -> case eq of {}

-- | Core open-context compiler and adequacy proof for both Layer 1 and Layer 2.
compileOpen ::
    foreach (modes :: List VarMode) (e :: Expr) ->
    SystemTFragmentCore allowFix sig rt tbl modes g e ty desc ->
    CompiledOpen modes e desc
compileOpen modes e frag = case frag of
    STF_Var (Is desc) lk -> case Is e of
        Is (EVar x) ->
            MkCompiledOpen
                (TOVar x)
                (HTOVar (Is (descToTTy desc)) (normalLookupTTy lk))
                ( \us rs env -> case lookupEnvNormal x us rs lk env of
                    MkNormalLookupRes rx lkR ad -> case closeRVar Zero rs x rx lkR of
                        Refl -> ad
                )
    STF_Match -> case Is e of
        Is (EMatch m) ->
            MkCompiledOpen
                (natToTOpen (matchFlagTag m))
                (natToTOpenTyped (matchFlagTag m))
                ( \us rs _ -> case closeRCon Zero rs Zero (matchFlagTag m) [] [] of
                    Refl -> case substTONatEq us (matchFlagTag m) of
                        Refl -> rAdeqMatchIntro m
                )
    STF_Lam (Is descA) (Is descB) dBody -> case Is e of
        Is (ELam _ _ _ body) -> case compileOpen (VMNormal descA : modes) body dBody of
            MkCompiledOpen oBody hBody adBody ->
                MkCompiledOpen
                    (absTO oBody)
                    (absTOTyped oBody (Is (descToTTy descA)) hBody)
                    ( \us rs env ->
                        mkRAdeqArr
                            descA
                            descB
                            (substTO us (absTO oBody))
                            (closeR rs (RLam (eraseTerm body)))
                            ( \ux rx trX adX ->
                                case closeRLam Zero rs (eraseTerm body) of
                                    Refl ->
                                        rAdeqRStepBwd
                                            descB
                                            (TApp (substTO us (absTO oBody)) ux)
                                            (RApp (RLam (closeRAt (Succ Zero) rs (eraseTerm body))) rx)
                                            (closeR (rx : rs) (eraseTerm body))
                                            RSBeta
                                            ( tRelTransfer
                                                descB
                                                (TApp (substTO us (absTO oBody)) ux)
                                                (substTO (ux : us) oBody)
                                                (closeR (rx : rs) (eraseTerm body))
                                                (tRelAbsTO oBody us us ux ux (Is (descToTTy descA)) hBody (envOkToTRel env) trX)
                                                (adBody (ux : us) (rx : rs) (EnvOkNormal trX adX env))
                                            )
                            )
                    )
    STF_LamR (Is descA) (Is descB) dBody -> case Is e of
        Is (ELamR _ _ _ _ body) -> case compileOpen (VMNormal descA : modes) body dBody of
            MkCompiledOpen oBody hBody adBody ->
                MkCompiledOpen
                    (absTO oBody)
                    (absTOTyped oBody (Is (descToTTy descA)) hBody)
                    ( \us rs env ->
                        mkRAdeqArr
                            descA
                            descB
                            (substTO us (absTO oBody))
                            (closeR rs (RLam (eraseTerm body)))
                            ( \ux rx trX adX ->
                                case closeRLam Zero rs (eraseTerm body) of
                                    Refl ->
                                        rAdeqRStepBwd
                                            descB
                                            (TApp (substTO us (absTO oBody)) ux)
                                            (RApp (RLam (closeRAt (Succ Zero) rs (eraseTerm body))) rx)
                                            (closeR (rx : rs) (eraseTerm body))
                                            RSBeta
                                            ( tRelTransfer
                                                descB
                                                (TApp (substTO us (absTO oBody)) ux)
                                                (substTO (ux : us) oBody)
                                                (closeR (rx : rs) (eraseTerm body))
                                                (tRelAbsTO oBody us us ux ux (Is (descToTTy descA)) hBody (envOkToTRel env) trX)
                                                (adBody (ux : us) (rx : rs) (EnvOkNormal trX adX env))
                                            )
                            )
                    )
    STF_App (Is descA) (Is descB) df dArg -> case Is e of
        Is (EApp f arg) -> case compileOpen modes f df of
            MkCompiledOpen oF hF adF -> case compileOpen modes arg dArg of
                MkCompiledOpen oArg hArg adArg ->
                    MkCompiledOpen
                        (TOApp oF oArg)
                        (HTOApp (Is (descToTTy descA)) (Is (descToTTy descB)) hF hArg)
                        ( \us rs env ->
                            case closeRApp Zero rs (eraseTerm f) (eraseTerm arg) of
                                Refl ->
                                    adF
                                        us
                                        rs
                                        env
                                        (substTO us oArg)
                                        (closeR rs (eraseTerm arg))
                                        (fundTRelOpen (varModesToTTys modes) oArg (descToTTy descA) us us hArg (envOkToTRel env))
                                        (adArg us rs env)
                        )
    STF_TLamIdx (Is descB) dBody -> case Is e of
        Is (ETLam _ _ body) -> case compileOpen (VMIrrel : modes) body dBody of
            MkCompiledOpen oBody hBody adBody ->
                MkCompiledOpen
                    (absTO oBody)
                    (absTOTyped oBody (Is TNat) hBody)
                    ( \us rs env ->
                        case closeRBox Zero rs (eraseTerm body) of
                            Refl ->
                                rAdeqRStepBwd
                                    descB
                                    (TApp (substTO us (absTO oBody)) TZ)
                                    (RUnbox (RBox (closeRAt (Succ Zero) rs (eraseTerm body))))
                                    (closeR (RAbsurd : rs) (eraseTerm body))
                                    RSUnbox
                                    ( tRelTransfer
                                        descB
                                        (TApp (substTO us (absTO oBody)) TZ)
                                        (substTO (TZ : us) oBody)
                                        (closeR (RAbsurd : rs) (eraseTerm body))
                                        (tRelAbsTO oBody us us TZ TZ (Is TNat) hBody (envOkToTRel env) tRelZ)
                                        (adBody (TZ : us) (RAbsurd : rs) (EnvOkIrrel tRelZ env))
                                    )
                    )
    STF_TAppIdx (Is descB) df -> case Is e of
        Is (ETApp f _) -> case compileOpen modes f df of
            MkCompiledOpen oF hF adF ->
                MkCompiledOpen
                    (TOApp oF TOZ)
                    (HTOApp (Is TNat) (Is (descToTTy descB)) hF HTOZ)
                    ( \us rs env -> case closeRUnbox Zero rs (eraseTerm f) of
                        Refl -> adF us rs env
                    )
    STF_CoLam (Is descB) dBody -> case Is e of
        Is (ECoLam _ _ body) -> case compileOpen (VMIrrel : modes) body dBody of
            MkCompiledOpen oBody hBody adBody ->
                MkCompiledOpen
                    (absTO oBody)
                    (absTOTyped oBody (Is TNat) hBody)
                    ( \us rs env ->
                        case closeRCoLam Zero rs (eraseTerm body) of
                            Refl ->
                                rAdeqRStepBwd
                                    descB
                                    (TApp (substTO us (absTO oBody)) TZ)
                                    (RCoApp (RCoLam (closeRAt (Succ Zero) rs (eraseTerm body))))
                                    (closeR (RAbsurd : rs) (eraseTerm body))
                                    RSCoBeta
                                    ( tRelTransfer
                                        descB
                                        (TApp (substTO us (absTO oBody)) TZ)
                                        (substTO (TZ : us) oBody)
                                        (closeR (RAbsurd : rs) (eraseTerm body))
                                        (tRelAbsTO oBody us us TZ TZ (Is TNat) hBody (envOkToTRel env) tRelZ)
                                        (adBody (TZ : us) (RAbsurd : rs) (EnvOkIrrel tRelZ env))
                                    )
                    )
    STF_CoLamR (Is descB) dBody -> case Is e of
        Is (ECoLamR _ _ body) -> case compileOpen (VMIrrel : modes) body dBody of
            MkCompiledOpen oBody hBody adBody ->
                MkCompiledOpen
                    (absTO oBody)
                    (absTOTyped oBody (Is TNat) hBody)
                    ( \us rs env ->
                        case closeRCoLam Zero rs (eraseTerm body) of
                            Refl ->
                                rAdeqRStepBwd
                                    descB
                                    (TApp (substTO us (absTO oBody)) TZ)
                                    (RCoApp (RCoLam (closeRAt (Succ Zero) rs (eraseTerm body))))
                                    (closeR (RAbsurd : rs) (eraseTerm body))
                                    RSCoBeta
                                    ( tRelTransfer
                                        descB
                                        (TApp (substTO us (absTO oBody)) TZ)
                                        (substTO (TZ : us) oBody)
                                        (closeR (RAbsurd : rs) (eraseTerm body))
                                        (tRelAbsTO oBody us us TZ TZ (Is TNat) hBody (envOkToTRel env) tRelZ)
                                        (adBody (TZ : us) (RAbsurd : rs) (EnvOkIrrel tRelZ env))
                                    )
                    )
    STF_CoApp (Is descB) df -> case Is e of
        Is (ECoApp f _) -> case compileOpen modes f df of
            MkCompiledOpen oF hF adF ->
                MkCompiledOpen
                    (TOApp oF TOZ)
                    (HTOApp (Is TNat) (Is (descToTTy descB)) hF HTOZ)
                    ( \us rs env -> case closeRCoApp Zero rs (eraseTerm f) of
                        Refl -> adF us rs env
                    )
    STF_CoAppR (Is descB) df -> case Is e of
        Is (ECoAppR f _) -> case compileOpen modes f df of
            MkCompiledOpen oF hF adF ->
                MkCompiledOpen
                    (TOApp oF TOZ)
                    (HTOApp (Is TNat) (Is (descToTTy descB)) hF HTOZ)
                    ( \us rs env -> case closeRCoApp Zero rs (eraseTerm f) of
                        Refl -> adF us rs env
                    )
    STF_Cast _ de -> case Is e of
        Is (ECast e1 _) -> case compileOpen modes e1 de of
            MkCompiledOpen o h ad -> MkCompiledOpen o h ad
    STF_CastR _ de -> case Is e of
        Is (ECastR e1 _) -> case compileOpen modes e1 de of
            MkCompiledOpen o h ad -> MkCompiledOpen o h ad
    STF_ConNatZ (Is d) _ ->
        MkCompiledOpen
            TOZ
            HTOZ
            ( \_ rs _ -> case closeRCon Zero rs (Succ d) Zero [] [] of
                Refl -> rAdeqNatIntroZero d
            )
    STF_ConNatS (Is d) _ de -> case Is e of
        Is (ECon _ _ _ _ _ _ [e1]) -> case compileOpen modes e1 de of
            MkCompiledOpen oE hE adE ->
                MkCompiledOpen
                    (TOApp TOSucc oE)
                    (HTOApp (Is TNat) (Is TNat) HTOSucc hE)
                    ( \us rs env -> case closeRCon Zero rs (Succ d) (Succ Zero) [TagTm] [eraseTerm e1] of
                        Refl -> rAdeqNatIntroSucc d (substTO us oE) (closeR rs (eraseTerm e1)) (adE us rs env)
                    )
    STF_ConEnum (Is d) (Is k) (Is ords) (Is i) (Is ord) _ lt lk aet ->
        MkCompiledOpen
            (natToTOpen i)
            (natToTOpenTyped i)
            ( \us rs _ -> case closeRCon Zero rs (Succ d) i ord [] of
                Refl -> case substTONatEq us i of
                    Refl -> rAdeqEnumIntro d k ords i ord lt lk aet
            )
    STF_ConWrap (Is d) (Is ord) (Is inner) _ oft de -> case Is e of
        Is (ECon _ _ _ _ _ _ [e1]) -> case compileOpen modes e1 de of
            MkCompiledOpen oE hE adE ->
                MkCompiledOpen
                    oE
                    hE
                    ( \us rs env -> case closeRCon Zero rs (Succ d) Zero ord [eraseTerm e1] of
                        Refl -> rAdeqWrapIntro d ord inner (substTO us oE) (closeR rs (eraseTerm e1)) oft (adE us rs env)
                    )
    STF_CaseMatch (Is descR) de dm du -> case Is e of
        Is (ECaseMatch eScrut _ m u) -> case compileOpen modes eScrut de of
            MkCompiledOpen oE hE adE -> case compileOpen modes m dm of
                MkCompiledOpen oM hM adM -> case compileOpen modes u du of
                    MkCompiledOpen oU hU adU ->
                        let tR = descToTTy descR
                            hCase =
                                HTOApp
                                    (Is TNat)
                                    (Is tR)
                                    ( HTOApp
                                        (Is (TArr TNat (TArr tR tR)))
                                        (Is (TArr TNat tR))
                                        ( HTOApp
                                            (Is tR)
                                            (Is (TArr (TArr TNat (TArr tR tR)) (TArr TNat tR)))
                                            (HTORec (Is tR))
                                            hM
                                        )
                                        (tKConstOpen (Is TNat) (tKConstOpen (Is tR) hU))
                                    )
                                    hE
                         in MkCompiledOpen
                                (matchCaseTO oM oU oE)
                                hCase
                                ( \us rs env -> case closeRCase Zero rs (eraseTerm eScrut) [eraseTerm m, eraseTerm u] of
                                    Refl -> case adE us rs env of
                                        MkMatchAdeq (Is Matchable) (NumZero stU) stR ->
                                            rAdeqTStepBwd
                                                descR
                                                (substTO us (matchCaseTO oM oU oE))
                                                (substTO us oM)
                                                (RCase (closeR rs (eraseTerm eScrut)) [closeR rs (eraseTerm m), closeR rs (eraseTerm u)])
                                                (TWStepRecZ stU)
                                                ( rAdeqRStepsBwd
                                                    descR
                                                    (substTO us oM)
                                                    (RCase (closeR rs (eraseTerm eScrut)) [closeR rs (eraseTerm m), closeR rs (eraseTerm u)])
                                                    (closeR rs (eraseTerm m))
                                                    (starTrans (rStepsCaseScrut stR) (starSingle (RSCase ReadyEnd LHere)))
                                                    (adM us rs env)
                                                )
                                        MkMatchAdeq (Is Unmatchable) (NumSucc stU _) stR ->
                                            case whnfStepsTarget (substTO us oE) stU of
                                                Reveal (TApp TSucc uM) Refl ->
                                                    let uR = substTO us (matchCaseTO oM oU oE)
                                                        rC = RCase (closeR rs (eraseTerm eScrut)) [closeR rs (eraseTerm m), closeR rs (eraseTerm u)]
                                                        u1 = TApp (TApp (TApp TK (TApp TK (substTO us oU))) uM) (TApp (TApp (TApp TRec (substTO us oM)) (TApp TK (TApp TK (substTO us oU)))) uM)
                                                        u2 = TApp (TApp TK (substTO us oU)) (TApp (TApp (TApp TRec (substTO us oM)) (TApp TK (TApp TK (substTO us oU)))) uM)
                                                     in rAdeqTStepBwd
                                                            descR
                                                            uR
                                                            u1
                                                            rC
                                                            (TWStepRecS stU)
                                                            ( rAdeqTStepBwd
                                                                descR
                                                                u1
                                                                u2
                                                                rC
                                                                (TWStepAppL TWStepK)
                                                                ( rAdeqTStepBwd
                                                                    descR
                                                                    u2
                                                                    (substTO us oU)
                                                                    rC
                                                                    TWStepK
                                                                    ( rAdeqRStepsBwd
                                                                        descR
                                                                        (substTO us oU)
                                                                        rC
                                                                        (closeR rs (eraseTerm u))
                                                                        (starTrans (rStepsCaseScrut stR) (starSingle (RSCase ReadyEnd (LThere LHere))))
                                                                        (adU us rs env)
                                                                    )
                                                                )
                                                            )
                                                Reveal _ eq -> case eq of {}
                                )
    STF_CaseNat (Is d) (Is descR) de dZ dS -> case Is e of
        Is (ECase _ eScrut _ [altZ, altS]) -> case compileOpen modes eScrut de of
            MkCompiledOpen oE hE adE -> case compileOpen modes altZ dZ of
                MkCompiledOpen oZ hZ adZ -> case compileOpen modes altS dS of
                    MkCompiledOpen oS hS adS ->
                        let tR = descToTTy descR
                            hCase =
                                HTOApp
                                    (Is TNat)
                                    (Is tR)
                                    ( HTOApp
                                        (Is (TArr TNat (TArr tR tR)))
                                        (Is (TArr TNat tR))
                                        ( HTOApp
                                            (Is tR)
                                            (Is (TArr (TArr TNat (TArr tR tR)) (TArr TNat tR)))
                                            (HTORec (Is tR))
                                            hZ
                                        )
                                        (tSKKOpen TNat tR tR hS)
                                    )
                                    hE
                         in MkCompiledOpen
                                (natCaseTO oZ oS oE)
                                hCase
                                ( \us rs env -> case closeRCase Zero rs (eraseTerm eScrut) [eraseTerm altZ, eraseTerm altS] of
                                    Refl ->
                                        let rC = RCase (closeR rs (eraseTerm eScrut)) [closeR rs (eraseTerm altZ), closeR rs (eraseTerm altS)]
                                         in case adE us rs env of
                                                MkNatAdeq (Is Zero) (NumZero stU) (RNumZero stR) ->
                                                    rAdeqTStepBwd
                                                        descR
                                                        (substTO us (natCaseTO oZ oS oE))
                                                        (substTO us oZ)
                                                        rC
                                                        (TWStepRecZ stU)
                                                        ( rAdeqRStepsBwd
                                                            descR
                                                            (substTO us oZ)
                                                            rC
                                                            (closeR rs (eraseTerm altZ))
                                                            (starTrans (rStepsCaseScrut stR) (starSingle (RSCase ReadyEnd LHere)))
                                                            (adZ us rs env)
                                                        )
                                                MkNatAdeq (Is (Succ k')) (NumSucc stU numM) (RNumSucc (Is rM) stR rNumM) ->
                                                    case whnfStepsTarget (substTO us oE) stU of
                                                        Reveal (TApp TSucc uM) Refl ->
                                                            let uS = substTO us oS
                                                                uRecM = TApp (TApp (TApp TRec (substTO us oZ)) (TApp (TApp TS (TApp TK TK)) uS)) uM
                                                                u1 = TApp (TApp (TApp (TApp TS (TApp TK TK)) uS) uM) uRecM
                                                                u2 = TApp (TApp (TApp (TApp TK TK) uM) (TApp uS uM)) uRecM
                                                                u3 = TApp (TApp TK (TApp uS uM)) uRecM
                                                             in rAdeqTStepBwd
                                                                    descR
                                                                    (substTO us (natCaseTO oZ oS oE))
                                                                    u1
                                                                    rC
                                                                    (TWStepRecS stU)
                                                                    ( rAdeqTStepBwd
                                                                        descR
                                                                        u1
                                                                        u2
                                                                        rC
                                                                        (TWStepAppL TWStepS)
                                                                        ( rAdeqTStepBwd
                                                                            descR
                                                                            u2
                                                                            u3
                                                                            rC
                                                                            (TWStepAppL (TWStepAppL TWStepK))
                                                                            ( rAdeqTStepBwd
                                                                                descR
                                                                                u3
                                                                                (TApp uS uM)
                                                                                rC
                                                                                TWStepK
                                                                                ( rAdeqRStepsBwd
                                                                                    descR
                                                                                    (TApp uS uM)
                                                                                    rC
                                                                                    (RApp (closeR rs (eraseTerm altS)) rM)
                                                                                    (starTrans (rStepsCaseScrut stR) (starSingle (RSCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere))))
                                                                                    (adS us rs env uM rM (MkEqNat (Is k') numM numM) (MkNatAdeq (Is k') numM rNumM))
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                        Reveal _ eq -> case eq of {}
                                )
    STF_CaseRNat (Is d) (Is descR) de dZ dS -> case Is e of
        Is (ECaseR _ _ eScrut _ _ [altZ, altS]) -> case compileOpen modes eScrut de of
            MkCompiledOpen oE hE adE -> case compileOpen modes altZ dZ of
                MkCompiledOpen oZ hZ adZ -> case compileOpen modes altS dS of
                    MkCompiledOpen oS hS adS ->
                        let tR = descToTTy descR
                            hCase =
                                HTOApp
                                    (Is TNat)
                                    (Is tR)
                                    ( HTOApp
                                        (Is (TArr TNat (TArr tR tR)))
                                        (Is (TArr TNat tR))
                                        ( HTOApp
                                            (Is tR)
                                            (Is (TArr (TArr TNat (TArr tR tR)) (TArr TNat tR)))
                                            (HTORec (Is tR))
                                            (HTOApp (Is TNat) (Is tR) hZ HTOZ)
                                        )
                                        (tSKKOpen TNat tR tR (tSArgZOpen TNat tR hS))
                                    )
                                    hE
                         in MkCompiledOpen
                                (natCaseRTO oZ oS oE)
                                hCase
                                ( \us rs env -> case closeRCaseR Zero rs (eraseTerm eScrut) [eraseTerm altZ, eraseTerm altS] of
                                    Refl ->
                                        let rC = RCaseR (closeR rs (eraseTerm eScrut)) [closeR rs (eraseTerm altZ), closeR rs (eraseTerm altS)]
                                         in case adE us rs env of
                                                MkNatAdeq (Is Zero) (NumZero stU) (RNumZero stR) ->
                                                    rAdeqTStepBwd
                                                        descR
                                                        (substTO us (natCaseRTO oZ oS oE))
                                                        (TApp (substTO us oZ) TZ)
                                                        rC
                                                        (TWStepRecZ stU)
                                                        ( rAdeqRStepsBwd
                                                            descR
                                                            (TApp (substTO us oZ) TZ)
                                                            rC
                                                            (RCoApp (closeR rs (eraseTerm altZ)))
                                                            (starTrans (rStepsCaseRScrut stR) (starSingle (RSCaseR ReadyEnd LHere)))
                                                            (adZ us rs env)
                                                        )
                                                MkNatAdeq (Is (Succ k')) (NumSucc stU numM) (RNumSucc (Is rM) stR rNumM) ->
                                                    case whnfStepsTarget (substTO us oE) stU of
                                                        Reveal (TApp TSucc uM) Refl ->
                                                            let uS = substTO us oS
                                                                uSZ = TApp (TApp TS uS) (TApp TK TZ)
                                                                uRecM = TApp (TApp (TApp TRec (TApp (substTO us oZ) TZ)) (TApp (TApp TS (TApp TK TK)) uSZ)) uM
                                                                u1 = TApp (TApp (TApp (TApp TS (TApp TK TK)) uSZ) uM) uRecM
                                                                u2 = TApp (TApp (TApp (TApp TK TK) uM) (TApp uSZ uM)) uRecM
                                                                u3 = TApp (TApp TK (TApp uSZ uM)) uRecM
                                                                u4 = TApp uSZ uM
                                                                u5 = TApp (TApp uS uM) (TApp (TApp TK TZ) uM)
                                                                trM = MkEqNat (Is k') numM numM
                                                                adSM = adS us rs env uM rM trM (MkNatAdeq (Is k') numM rNumM)
                                                                trS = fundTRelOpen (varModesToTTys modes) oS (TArr TNat (TArr TNat tR)) us us hS (envOkToTRel env)
                                                                trArgK = tRelStepL TNat (TApp (TApp TK TZ) uM) TZ TZ TWStepK tRelZ
                                                                adU5 = tRelTransfer descR u5 (TApp (TApp uS uM) TZ) (RCoApp (RApp (closeR rs (eraseTerm altS)) rM)) (trS uM uM trM (TApp (TApp TK TZ) uM) TZ trArgK) adSM
                                                             in rAdeqTStepBwd
                                                                    descR
                                                                    (substTO us (natCaseRTO oZ oS oE))
                                                                    u1
                                                                    rC
                                                                    (TWStepRecS stU)
                                                                    ( rAdeqTStepBwd
                                                                        descR
                                                                        u1
                                                                        u2
                                                                        rC
                                                                        (TWStepAppL TWStepS)
                                                                        ( rAdeqTStepBwd
                                                                            descR
                                                                            u2
                                                                            u3
                                                                            rC
                                                                            (TWStepAppL (TWStepAppL TWStepK))
                                                                            ( rAdeqTStepBwd
                                                                                descR
                                                                                u3
                                                                                u4
                                                                                rC
                                                                                TWStepK
                                                                                ( rAdeqTStepBwd
                                                                                    descR
                                                                                    u4
                                                                                    u5
                                                                                    rC
                                                                                    TWStepS
                                                                                    ( rAdeqRStepsBwd
                                                                                        descR
                                                                                        u5
                                                                                        rC
                                                                                        (RCoApp (RApp (closeR rs (eraseTerm altS)) rM))
                                                                                        (starTrans (rStepsCaseRScrut stR) (starSingle (RSCaseR (ReadyLazy LazyTm ReadyEnd) (LThere LHere))))
                                                                                        adU5
                                                                                    )
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                        Reveal _ eq -> case eq of {}
                                )
    STF_CaseEnum _ _ (Is ords) (Is descR) de eAlts -> case Is e of
        Is (ECase _ eScrut _ alts) -> case compileOpen modes eScrut de of
            MkCompiledOpen oE hE adE -> case compileEnumAlts modes alts ords descR eAlts of
                MkCompiledBranches os bTyped bAdeq ->
                    let tR = descToTTy descR
                     in MkCompiledOpen
                            (TOApp (enumSwitchTO tR os) oE)
                            (HTOApp (Is TNat) (Is tR) (enumSwitchTyped tR os bTyped) hE)
                            ( \us rs env -> case closeRCase Zero rs (eraseTerm eScrut) (eraseTerms alts) of
                                Refl ->
                                    let rAlts = closeRTermsAt Zero rs (eraseTerms alts)
                                        rC = RCase (closeR rs (eraseTerm eScrut)) rAlts
                                     in case adE us rs env of
                                            MkEnumAdeq (Is i) (Is ord) _ lkOrd aet numE stR ->
                                                case bAdeq us rs env of
                                                    BANil -> case lkOrd of {}
                                                    ba@(BACons _ _) -> case lookupByOrds rAlts ords i ba lkOrd of
                                                        MkLookupAtR rAlt lkR ->
                                                            case unconsList os Refl of
                                                                Is2 o0 osRest -> case unconsList rAlts Refl of
                                                                    Is2 r0 rRest -> case unconsList ords Refl of
                                                                        Is2 ord0 ordRest ->
                                                                            rAdeqRStepsBwd
                                                                                descR
                                                                                (TApp (substTO us (enumSwitchTO1 tR o0 osRest)) (substTO us oE))
                                                                                rC
                                                                                (rApplyOrd ord rAlt [])
                                                                                (starTrans (rStepsCaseScrut stR) (starSingle (RSCase (allErasedReady aet) lkR)))
                                                                                (enumSwitch1Adeq descR us o0 osRest r0 rRest ord0 ordRest i (substTO us oE) rAlt ord ba lkR lkOrd numE)
                            )
    STF_CaseREnum _ _ (Is ords) (Is descR) de eAlts -> case Is e of
        Is (ECaseR _ _ eScrut _ _ alts) -> case compileOpen modes eScrut de of
            MkCompiledOpen oE hE adE -> case compileEnumRAlts modes alts ords descR eAlts of
                MkCompiledRBranches os bTyped bAdeq ->
                    let tR = descToTTy descR
                     in MkCompiledOpen
                            (TOApp (enumSwitchTO tR os) oE)
                            (HTOApp (Is TNat) (Is tR) (enumSwitchTyped tR os bTyped) hE)
                            ( \us rs env -> case closeRCaseR Zero rs (eraseTerm eScrut) (eraseTerms alts) of
                                Refl ->
                                    let rAlts = closeRTermsAt Zero rs (eraseTerms alts)
                                        rC = RCaseR (closeR rs (eraseTerm eScrut)) rAlts
                                     in case adE us rs env of
                                            MkEnumAdeq (Is i) (Is ord) _ lkOrd aet numE stR ->
                                                case bAdeq us rs env of
                                                    RBANil -> case lkOrd of {}
                                                    ba@(RBACons _ _) -> case lookupByROrds rAlts ords i ba lkOrd of
                                                        MkLookupAtR rAlt lkR ->
                                                            case unconsList os Refl of
                                                                Is2 o0 osRest -> case unconsList rAlts Refl of
                                                                    Is2 r0 rRest -> case unconsList ords Refl of
                                                                        Is2 _ ordRest ->
                                                                            rAdeqRStepsBwd
                                                                                descR
                                                                                (TApp (substTO us (enumSwitchTO1 tR o0 osRest)) (substTO us oE))
                                                                                rC
                                                                                (RCoApp (rApplyOrd ord rAlt []))
                                                                                (starTrans (rStepsCaseRScrut stR) (starSingle (RSCaseR (allErasedReady aet) lkR)))
                                                                                (enumRSwitch1Adeq descR us o0 osRest r0 rRest ordRest i (substTO us oE) rAlt ord ba lkR lkOrd numE)
                            )
    STF_CaseWrap (Is d) (Is ord) (Is inner) (Is descR) de _ wad dAlt -> case Is e of
        Is (ECase _ eScrut _ [alt]) -> case wrapAltDescVal inner descR wad of
            Is altDesc -> case compileOpen modes eScrut de of
                MkCompiledOpen oE hE adE -> case compileOpen modes alt dAlt of
                    MkCompiledOpen oAlt hAlt adAlt ->
                        MkCompiledOpen
                            (applyWrapTO ord oAlt oE)
                            (applyWrapAlt ord inner descR altDesc oAlt oE wad hAlt hE)
                            ( \us rs env -> case closeRCase Zero rs (eraseTerm eScrut) [eraseTerm alt] of
                                Refl ->
                                    let rC = RCase (closeR rs (eraseTerm eScrut)) [closeR rs (eraseTerm alt)]
                                        trE = fundTRelOpen (varModesToTTys modes) oE (descToTTy inner) us us hE (envOkToTRel env)
                                     in case adE us rs env of
                                            MkBoth (MkWrapVal (Is x) oft stCon) adUnwrapped ->
                                                let adX = rAdeqUnwrapField d ord inner (substTO us oE) (closeR rs (eraseTerm eScrut)) x oft stCon adUnwrapped
                                                 in rAdeqRStepsBwd
                                                        descR
                                                        (substTO us (applyWrapTO ord oAlt oE))
                                                        rC
                                                        (rApplyOrd ord (closeR rs (eraseTerm alt)) [x])
                                                        (starTrans (rStepsCaseScrut stCon) (starSingle (RSCase (oneFieldReady oft) LHere)))
                                                        (applyWrapAdeq ord inner descR altDesc us oAlt oE (closeR rs (eraseTerm alt)) x wad trE adX (adAlt us rs env))
                            )
    STF_CaseRWrap (Is d) (Is inner) (Is descR) de dAlt -> case Is e of
        Is (ECaseR _ _ eScrut _ _ [alt]) -> case compileOpen modes eScrut de of
            MkCompiledOpen oE hE adE -> case compileOpen modes alt dAlt of
                MkCompiledOpen oAlt hAlt adAlt ->
                    MkCompiledOpen
                        (TOApp (TOApp oAlt oE) TOZ)
                        (HTOApp (Is TNat) (Is (descToTTy descR)) (HTOApp (Is (descToTTy inner)) (Is (TArr TNat (descToTTy descR))) hAlt hE) HTOZ)
                        ( \us rs env -> case closeRCaseR Zero rs (eraseTerm eScrut) [eraseTerm alt] of
                            Refl ->
                                let rC = RCaseR (closeR rs (eraseTerm eScrut)) [closeR rs (eraseTerm alt)]
                                    trE = fundTRelOpen (varModesToTTys modes) oE (descToTTy inner) us us hE (envOkToTRel env)
                                 in case adE us rs env of
                                        MkBoth (MkWrapVal (Is x) oft stCon) adUnwrapped ->
                                            let adX = rAdeqUnwrapField d [TagTm] inner (substTO us oE) (closeR rs (eraseTerm eScrut)) x oft stCon adUnwrapped
                                             in rAdeqRStepsBwd
                                                    descR
                                                    (TApp (TApp (substTO us oAlt) (substTO us oE)) TZ)
                                                    rC
                                                    (RCoApp (RApp (closeR rs (eraseTerm alt)) x))
                                                    (starTrans (rStepsCaseRScrut stCon) (starSingle (RSCaseR (oneFieldReady oft) LHere)))
                                                    (adAlt us rs env (substTO us oE) x trE adX)
                        )
    STF_Let (Is descA) (Is descR) de db -> case Is e of
        Is (ELet _ _ e1 b) -> case compileOpen modes e1 de of
            MkCompiledOpen oE hE adE -> case compileOpen (VMNormal descA : modes) b db of
                MkCompiledOpen oB hB adB ->
                    MkCompiledOpen
                        (TOApp (absTO oB) oE)
                        (HTOApp (Is (descToTTy descA)) (Is (descToTTy descR)) (absTOTyped oB (Is (descToTTy descA)) hB) hE)
                        ( \us rs env -> case closeRLet Zero rs (eraseTerm e1) (eraseTerm b) of
                            Refl ->
                                let uE = substTO us oE
                                    rE = closeR rs (eraseTerm e1)
                                    trE = fundTRelOpen (varModesToTTys modes) oE (descToTTy descA) us us hE (envOkToTRel env)
                                 in rAdeqRStepBwd
                                        descR
                                        (TApp (substTO us (absTO oB)) uE)
                                        (RLet rE (closeRAt (Succ Zero) rs (eraseTerm b)))
                                        (closeR (rE : rs) (eraseTerm b))
                                        RSLet
                                        ( tRelTransfer
                                            descR
                                            (TApp (substTO us (absTO oB)) uE)
                                            (substTO (uE : us) oB)
                                            (closeR (rE : rs) (eraseTerm b))
                                            (tRelAbsTO oB us us uE uE (Is (descToTTy descA)) hB (envOkToTRel env) trE)
                                            (adB (uE : us) (rE : rs) (EnvOkNormal trE (adE us rs env) env))
                                        )
                        )
    STF_RecCall (Is descRes) lrp -> case Is e of
        Is (EApp (EVar _) (EVar mIdx)) ->
            MkCompiledOpen
                (TOVar (Succ (Succ mIdx)))
                (HTOVar (Is (descToTTy descRes)) (recPairLookupTTy lrp))
                ( \us rs env -> case closeRApp Zero rs (RVar (Succ (Succ mIdx))) (RVar mIdx) of
                    Refl -> case lookupEnvRecCall mIdx us rs lrp env of
                        MkRecCallLookupRes rm rFix lm lf adRec ->
                            case closeRVar Zero rs (Succ (Succ mIdx)) rFix lf of
                                Refl -> case closeRVar Zero rs mIdx rm lm of
                                    Refl -> adRec
                )
    STF_PrimRecNat (Is d) (Is descRes) _ dZ dStep -> case Is e of
        Is (EFix _ (ELam _ _ _ (ECase _ _ _ [altZ, ELam _ _ _ stepBody]))) ->
            case compileOpen (VMNormal (TDNat d) : VMForbidden : modes) altZ dZ of
                MkCompiledOpen oZ hZ adZ -> case compileOpen (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes) stepBody dStep of
                    MkCompiledOpen oStep hStep adStep ->
                        let tRes = descToTTy descRes
                            oBase = drop2ZTO oZ
                            oStepFn = recStepOptTO oStep
                            hBase = drop2ZTyped oZ (Is tRes) hZ
                            hStepFn = recStepOptTyped oStep (Is tRes) hStep
                            hFix =
                                HTOApp
                                    (Is (TArr TNat (TArr tRes tRes)))
                                    (Is (TArr TNat tRes))
                                    (HTOApp (Is tRes) (Is (TArr (TArr TNat (TArr tRes tRes)) (TArr TNat tRes))) (HTORec (Is tRes)) hBase)
                                    hStepFn
                         in MkCompiledOpen
                                (TOApp (TOApp TORec oBase) oStepFn)
                                hFix
                                ( \us rs env ->
                                    mkRAdeqArr
                                        (TDNat d)
                                        descRes
                                        (TApp (TApp TRec (substTO us oBase)) (substTO us oStepFn))
                                        (closeR rs (RFix (RLam (RCase (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)]))))
                                        ( \uN rN _ (MkNatAdeq (Is k) numU rNum) ->
                                            primRecNatLoop modes d descRes us rs oZ oStep altZ stepBody k uN rN hZ hStep adZ adStep env numU rNum
                                        )
                                )
    STF_PrimRecNatLamR (Is d) (Is descRes) _ dZ dStep -> case Is e of
        Is (EFix _ (ELamR _ _ _ _ (ECase _ _ _ [altZ, ELamR _ _ _ _ stepBody]))) ->
            case compileOpen (VMNormal (TDNat d) : VMForbidden : modes) altZ dZ of
                MkCompiledOpen oZ hZ adZ -> case compileOpen (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes) stepBody dStep of
                    MkCompiledOpen oStep hStep adStep ->
                        let tRes = descToTTy descRes
                            oBase = drop2ZTO oZ
                            oStepFn = recStepOptTO oStep
                            hBase = drop2ZTyped oZ (Is tRes) hZ
                            hStepFn = recStepOptTyped oStep (Is tRes) hStep
                            hFix =
                                HTOApp
                                    (Is (TArr TNat (TArr tRes tRes)))
                                    (Is (TArr TNat tRes))
                                    (HTOApp (Is tRes) (Is (TArr (TArr TNat (TArr tRes tRes)) (TArr TNat tRes))) (HTORec (Is tRes)) hBase)
                                    hStepFn
                         in MkCompiledOpen
                                (TOApp (TOApp TORec oBase) oStepFn)
                                hFix
                                ( \us rs env ->
                                    mkRAdeqArr
                                        (TDNat d)
                                        descRes
                                        (TApp (TApp TRec (substTO us oBase)) (substTO us oStepFn))
                                        (closeR rs (RFix (RLam (RCase (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)]))))
                                        ( \uN rN _ (MkNatAdeq (Is k) numU rNum) ->
                                            primRecNatLoop modes d descRes us rs oZ oStep altZ stepBody k uN rN hZ hStep adZ adStep env numU rNum
                                        )
                                )
    STF_PrimRecRNat (Is d) (Is descRes) _ dZ dStep -> case Is e of
        Is (EFix _ (ELamR _ _ _ _ (ECaseR _ _ _ _ _ [altZ, ELamR _ _ _ _ stepBody]))) ->
            case compileOpen (VMNormal (TDNat d) : VMForbidden : modes) altZ dZ of
                MkCompiledOpen oZ hZ adZ -> case compileOpen (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes) stepBody dStep of
                    MkCompiledOpen oStep hStep adStep ->
                        let tRes = descToTTy descRes
                            oBase = appZOpt (drop2ZTO oZ)
                            oStepZ = appZOpt oStep
                            hStepZ = appZOptTyped oStep (Is tRes) hStep
                            oStepFn = recStepOptTO oStepZ
                            hBase = appZOptTyped (drop2ZTO oZ) (Is tRes) (drop2ZTyped oZ (Is (TArr TNat tRes)) hZ)
                            hStepFn = recStepOptTyped oStepZ (Is tRes) hStepZ
                            hFix =
                                HTOApp
                                    (Is (TArr TNat (TArr tRes tRes)))
                                    (Is (TArr TNat tRes))
                                    (HTOApp (Is tRes) (Is (TArr (TArr TNat (TArr tRes tRes)) (TArr TNat tRes))) (HTORec (Is tRes)) hBase)
                                    hStepFn
                         in MkCompiledOpen
                                (TOApp (TOApp TORec oBase) oStepFn)
                                hFix
                                ( \us rs env ->
                                    mkRAdeqArr
                                        (TDNat d)
                                        descRes
                                        (TApp (TApp TRec (substTO us oBase)) (substTO us oStepFn))
                                        (closeR rs (RFix (RLam (RCaseR (RVar Zero) [eraseTerm altZ, RLam (eraseTerm stepBody)]))))
                                        ( \uN rN _ (MkNatAdeq (Is k) numU rNum) ->
                                            primRecRNatLoop modes d descRes us rs oZ oStep altZ stepBody k uN rN hZ hStep adZ adStep env numU rNum
                                        )
                                )

substTONatEq :: foreach (us :: List TTerm) (n :: Nat) -> substTO us (natToTOpen n) :~: closeTO (natToTOpen n)
substTONatEq _ Zero = Refl
substTONatEq us (Succ n) = case substTONatEq us n of Refl -> Refl

-- | Result of compiling a closed Dependent Core term into strongly-normalizing Gödel System T.
type CompiledSysT :: Sig -> Expr -> Ty -> Type
data CompiledSysT sig e ty where
    MkCompiledSysT ::
        foreach (rt :: RoleTable) (desc :: SysTTyDesc) (tt :: TTerm) ->
        descToSkel desc :~: skel0 sig rt ty ->
        HasSysT tt (descToTTy desc) ->
        RAdeq desc tt (eraseTerm e) ->
        CompiledSysT sig e ty

compileClosedCore ::
    foreach (sig :: Sig) (rt :: RoleTable) (desc :: SysTTyDesc) (e :: Expr) (ty :: Ty) ->
    descToSkel desc :~: skel0 sig rt ty ->
    SystemTFragmentCore allowFix sig rt tbl [] [] e ty desc ->
    CompiledSysT sig e ty
compileClosedCore _ rt desc e _ eq core =
    case compileOpen [] e core of
        MkCompiledOpen o hO adO -> case substTOClosedEq hO of
            Refl ->
                MkCompiledSysT
                    rt
                    desc
                    (closeTO o)
                    eq
                    (closeTOTyped hO)
                    (adO [] [] EnvOkNil)

-- | Compile a closed Layer-1 'LogicalHasType' derivation with its 'SystemTFragment' witness into Gödel System T.
compileSystemT ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalHasType sig [] L0 e ty ->
    SystemTFragment sig [] e ty ->
    CompiledSysT sig e ty
compileSystemT sig e ty _ (MkSystemTFragment rt _ _ desc MFCNil _ _ _ _ eq core) =
    compileClosedCore sig rt desc e ty eq core

-- | Compile a closed Layer-2 'HasType' derivation with its 'SystemTExtFragment' witness into Gödel System T.
compileSystemTExt ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    HasType sig [] e ty ->
    SystemTExtFragment sig [] e ty ->
    CompiledSysT sig e ty
compileSystemTExt sig e ty _ (MkSystemTExtFragment rt _ _ desc MFCNil _ _ _ _ eq core) =
    compileClosedCore sig rt desc e ty eq core

-- | Result of compiling a closed Dependent Core term with a full strong normalization witness ('SNT').
type CompiledSN :: Sig -> Expr -> Ty -> Type
data CompiledSN sig e ty where
    MkCompiledSN ::
        foreach (rt :: RoleTable) (desc :: SysTTyDesc) (tt :: TTerm) ->
        descToSkel desc :~: skel0 sig rt ty ->
        HasSysT tt (descToTTy desc) ->
        RAdeq desc tt (eraseTerm e) ->
        SNT tt ->
        CompiledSN sig e ty

-- | Derive full strong normalization ('SNT') for any compiled System T term (all types).
compiledStronglyNormalizes :: CompiledSysT sig e ty -> CompiledSN sig e ty
compiledStronglyNormalizes (MkCompiledSysT rt desc tt eq hSys ad) =
    MkCompiledSN rt desc tt eq hSys ad (sysTStronglyNormalizes tt (descToTTy desc) hSys)

-- | Compile a closed Layer-1 'LogicalHasType' derivation into System T with a full 'SNT' witness.
compileSystemTSN ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalHasType sig [] L0 e ty ->
    SystemTFragment sig [] e ty ->
    CompiledSN sig e ty
compileSystemTSN sig e ty h frag =
    compiledStronglyNormalizes (compileSystemT sig e ty h frag)

-- | Compile a closed Layer-2 'HasType' derivation into System T with a full 'SNT' witness.
compileSystemTExtSN ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    HasType sig [] e ty ->
    SystemTExtFragment sig [] e ty ->
    CompiledSN sig e ty
compileSystemTExtSN sig e ty h frag =
    compiledStronglyNormalizes (compileSystemTExt sig e ty h frag)

-- | Fuel-free operational numeral halt witness for any compiled System T term of type 'TNat'.
type CompiledNatResult :: Sig -> Expr -> Ty -> Type
data CompiledNatResult sig e ty where
    MkCompiledNatResult ::
        foreach (desc :: SysTTyDesc) (tt :: TTerm) ->
        descToTTy desc :~: TNat ->
        HasSysT tt TNat ->
        HaltsNat tt ->
        RAdeq desc tt (eraseTerm e) ->
        CompiledNatResult sig e ty

-- | Extract a fuel-free Tait 'HaltsNat' witness from any 'CompiledSysT' whose target type is 'TNat'.
compiledHaltsNat :: CompiledSysT sig e ty -> Maybe (CompiledNatResult sig e ty)
compiledHaltsNat (MkCompiledSysT _ desc tt _ hSys ad) = case reveal (descToTTy desc) of
    Reveal TNat Refl -> Just (MkCompiledNatResult desc tt Refl hSys (sysTNormalizes tt hSys) ad)
    Reveal (TArr _ _) _ -> Nothing

-- | End-to-end verified lowering result into MicroHs 20-combinator basis.
type CompiledMhsResult :: Sig -> Expr -> Ty -> Type
data CompiledMhsResult sig e ty where
    MkCompiledMhsResult ::
        foreach (desc :: SysTTyDesc) (tt :: TTerm) (n :: Nat) ->
        HasSysT tt TNat ->
        IsNumeral tt n ->
        RAdeq desc tt (eraseTerm e) ->
        CombHeadStepsTo (appProbesC (compileOpt (natToScottBoolLam tt)) (Succ (Succ Zero))) (CProbe (isZeroTag n)) ->
        CompiledMhsResult sig e ty

-- | End-to-end verified lowering result into pure @{S, K}@ combinators.
type CompiledSKResult :: Sig -> Expr -> Ty -> Type
data CompiledSKResult sig e ty where
    MkCompiledSKResult ::
        foreach (desc :: SysTTyDesc) (tt :: TTerm) (n :: Nat) ->
        HasSysT tt TNat ->
        IsNumeral tt n ->
        RAdeq desc tt (eraseTerm e) ->
        CombHeadStepsTo (appProbesC (lowerToSK (compileOpt (natToScottBoolLam tt))) (Succ (Succ Zero))) (CProbe (isZeroTag n)) ->
        CompiledSKResult sig e ty

-- | End-to-end verified lowering result all the way to single-combinator Barker Iota.
type CompiledIotaResult :: Sig -> Expr -> Ty -> Type
data CompiledIotaResult sig e ty where
    MkCompiledIotaResult ::
        foreach (desc :: SysTTyDesc) (tt :: TTerm) (n :: Nat) ->
        HasSysT tt TNat ->
        IsNumeral tt n ->
        RAdeq desc tt (eraseTerm e) ->
        IotaHeadStepsTo (appProbesI (skToIota (lowerToSK (compileOpt (natToScottBoolLam tt)))) (Succ (Succ Zero))) (IProbe (isZeroTag n)) ->
        CompiledIotaResult sig e ty

-- | Compile and lower a closed 'TNat'-valued System T term into Scott-encoded lambda with probe adequacy.
compileSystemTToLam :: CompiledSysT sig e ty -> Maybe (SystemTProbeResultWrapper sig e ty)
compileSystemTToLam cs = case compiledHaltsNat cs of
    Nothing -> Nothing
    Just (MkCompiledNatResult desc tt Refl hSys halts ad) ->
        Just (MkSystemTProbeWrapper desc tt hSys ad (embedSystemTtoLam tt halts))

-- | Wrapper pairing 'SystemTProbeResult' with its source 'RAdeq' witness.
data SystemTProbeResultWrapper sig e ty where
    MkSystemTProbeWrapper ::
        foreach (desc :: SysTTyDesc) (tt :: TTerm) ->
        HasSysT tt TNat ->
        RAdeq desc tt (eraseTerm e) ->
        SystemTProbeResult tt ->
        SystemTProbeResultWrapper sig e ty

-- | Compile and lower a closed 'TNat'-valued System T term into MicroHs combinators (fuel-free).
compileSystemTToMhs :: CompiledSysT sig e ty -> Maybe (CompiledMhsResult sig e ty)
compileSystemTToMhs cs = case compiledHaltsNat cs of
    Nothing -> Nothing
    Just (MkCompiledNatResult desc tt Refl hSys halts ad) ->
        case embedSystemTtoLam tt halts of
            MkSystemTProbe (Is n) num lamSteps ->
                Just (MkCompiledMhsResult desc tt n hSys num ad (embedSystemTtoMhs tt hSys lamSteps))

-- | Compile and lower a closed 'TNat'-valued System T term into pure @{S, K}@ combinators (fuel-free).
compileSystemTToSK :: CompiledSysT sig e ty -> Maybe (CompiledSKResult sig e ty)
compileSystemTToSK cs = case compiledHaltsNat cs of
    Nothing -> Nothing
    Just (MkCompiledNatResult desc tt Refl hSys halts ad) ->
        case embedSystemTtoLam tt halts of
            MkSystemTProbe (Is n) num lamSteps ->
                Just (MkCompiledSKResult desc tt n hSys num ad (embedSystemTtoSK tt hSys lamSteps))

-- | Compile and lower a closed Layer-1 System T term all the way to Barker Iota (fuel-free).
compileSystemTToIota ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalHasType sig [] L0 e ty ->
    SystemTFragment sig [] e ty ->
    Maybe (CompiledIotaResult sig e ty)
compileSystemTToIota sig e ty dl frag =
    case compiledHaltsNat (compileSystemT sig e ty dl frag) of
        Nothing -> Nothing
        Just (MkCompiledNatResult desc tt Refl hSys halts ad) ->
            case embedSystemTtoLam tt halts of
                MkSystemTProbe (Is n) num lamSteps ->
                    Just (MkCompiledIotaResult desc tt n hSys num ad (embedSystemTtoIota tt hSys lamSteps))

-- | Compile and lower a closed Layer-2 extended System T term all the way to Barker Iota (fuel-free).
compileSystemTExtToIota ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    HasType sig [] e ty ->
    SystemTExtFragment sig [] e ty ->
    Maybe (CompiledIotaResult sig e ty)
compileSystemTExtToIota sig e ty dh frag =
    case compiledHaltsNat (compileSystemTExt sig e ty dh frag) of
        Nothing -> Nothing
        Just (MkCompiledNatResult desc tt Refl hSys halts ad) ->
            case embedSystemTtoLam tt halts of
                MkSystemTProbe (Is n) num lamSteps ->
                    Just (MkCompiledIotaResult desc tt n hSys num ad (embedSystemTtoIota tt hSys lamSteps))

--------------------------------------------------------------------------------
-- Section 5: Total fail-closed kernel recognizers
--------------------------------------------------------------------------------

tySize :: Ty -> Nat
tySize (S.TApp f a) = Succ (plus (tySize f) (tySize a))
tySize (S.TArr _ _ _ a b) = Succ (plus (tySize a) (tySize b))
tySize (TPi _ _ _ a b) = Succ (plus (tySize a) (tySize b))
tySize (TAll _ _ (KTy a) b) = Succ (plus (tySize a) (tySize b))
tySize (TAll _ _ _ b) = Succ (tySize b)
tySize (TCoArr _ _ b) = Succ (tySize b)
tySize (TCoArrR _ _ b) = Succ (tySize b)
tySize _ = Succ Zero

-- | Recognize Level-0 'LogicalKArgs' from kernel 'KArgs' within a structural type-size budget.
recognizeLogicalKArgs0At ::
    Nat ->
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    KArgs sig g ts ks env ->
    Maybe (LogicalKArgs sig g ts ks env)
recognizeLogicalKArgs0At _ _ _ [] [] _ KArgsNil = Just LKArgsNil
recognizeLogicalKArgs0At fuel sig g (t : ts) (KType : ks) env (KArgsCons kt rest) =
    case recognizeLogicalKind0At fuel sig g t kt of
        Nothing -> Nothing
        Just lkt -> case recognizeLogicalKArgs0At fuel sig g ts ks (t : env) rest of
            Nothing -> Nothing
            Just lrest -> Just (LKArgsType lkt lrest)
recognizeLogicalKArgs0At fuel sig g (t : ts) (KTy _ : ks) env (KArgsCons ki rest) =
    case recognizeLogicalKArgs0At fuel sig g ts ks (t : env) rest of
        Nothing -> Nothing
        Just lrest -> Just (LKArgsIdx ki lrest)
recognizeLogicalKArgs0At _ _ _ _ (_ : _) _ _ = Nothing

-- | Recognize Level-0 'LogicalKArgs' from kernel 'KArgs'.
recognizeLogicalKArgs0 ::
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    KArgs sig g ts ks env ->
    Maybe (LogicalKArgs sig g ts ks env)
recognizeLogicalKArgs0 sig g ts ks env kar = recognizeLogicalKArgs0At (tysSize ts) sig g ts ks env kar
  where
    tysSize :: List Ty -> Nat
    tysSize [] = Zero
    tysSize (u : us) = plus (tySize u) (tysSize us)

-- | Structural-budget worker for 'recognizeLogicalKind0'.
recognizeLogicalKind0At ::
    Nat ->
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalKind sig g L0 t KType)
recognizeLogicalKind0At Zero _ _ _ _ = Nothing
recognizeLogicalKind0At _ _ _ (TVar _) (KVarT l) = Just (LKVarT l)
recognizeLogicalKind0At _ _ _ TMatchability KMatchability = Just LKMatchability
recognizeLogicalKind0At (Succ fuel) sig g (S.TArr _ _ _ a (TPrim _)) (KArrPrim km kmp ka) =
    case recognizeLogicalKind0At fuel sig g a ka of
        Nothing -> Nothing
        Just lka -> Just (LKArrPrim km kmp lka)
recognizeLogicalKind0At (Succ fuel) sig g (S.TArr _ _ _ a b) (KArr km kmp ka kb) =
    case recognizeLogicalKind0At fuel sig g a ka of
        Nothing -> Nothing
        Just lka -> case recognizeLogicalKind0At fuel sig g b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKArr km kmp lka lkb)
recognizeLogicalKind0At (Succ fuel) sig g (TPi _ _ _ a b) (KPi eq kmp ka kb) =
    case recognizeLogicalKind0At fuel sig g a ka of
        Nothing -> Nothing
        Just lka -> case recognizeLogicalKind0At fuel sig (ERet a : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKPi eq kmp lka lkb)
recognizeLogicalKind0At (Succ fuel) sig g (TAll _ _ (KTy (TPrim p)) b) (KAll km WfKPrimIndex kb) =
    case recognizeLogicalKind0At fuel sig (EType (KTy (TPrim p)) : g) b kb of
        Nothing -> Nothing
        Just lkb -> Just (LKAllIdx km LWIKPrim lkb)
recognizeLogicalKind0At (Succ fuel) sig g (TAll _ _ (KTy a) b) (KAll km (WfKTy ka) kb) =
    case recognizeLogicalKind0At fuel sig g a ka of
        Nothing -> Nothing
        Just lka -> case recognizeLogicalKind0At fuel sig (EType (KTy a) : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKAllIdx km (LWIKTy lka) lkb)
recognizeLogicalKind0At (Succ _) _ _ (TAll _ _ _ _) (KAll _ _ _) = Nothing
recognizeLogicalKind0At (Succ fuel) sig g (TCoArr t1 t2 b) (KCoArr k1 k2 kb) =
    case kindOfD sig g t1 k1 of
        Is ki1 -> case kindOfD sig g t2 k2 of
            Is ki2 -> case eqKind ki1 ki2 of
                Nothing -> Nothing
                Just Refl -> case recognizeLogicalKind0At fuel sig (ECoer t1 t2 : g) b kb of
                    Nothing -> Nothing
                    Just lkb -> Just (LKCoArr k1 k2 lkb)
recognizeLogicalKind0At (Succ fuel) sig g (TCoArrR t1 t2 b) (KCoArrR k1 k2 kb) =
    case recognizeLogicalKind0At fuel sig (ECoerR t1 t2 : g) b kb of
        Nothing -> Nothing
        Just lkb -> Just (LKCoArrR k1 k2 lkb)
recognizeLogicalKind0At (Succ fuel) sig g t hk =
    case reveal (tConSpine t) of
        Reveal (IsConSpine d ts) eqSp ->
            case lookupAt sig d of
                Nothing -> Nothing
                Just (Found decl ld) ->
                    case decl of
                        MkDecl ks _ ->
                            case tConSpineSound t eqSp of
                                Refl ->
                                    let kar = kindToKArgs t Refl (Is ks) ld hk eqSp
                                     in case recognizeLogicalKArgs0At fuel sig g ts ks [] kar of
                                            Nothing -> Nothing
                                            Just lkar -> Just (LKConApp (Is d) (Is ts) ld lkar)
                        MkNewDecl ks _ ->
                            case tConSpineSound t eqSp of
                                Refl ->
                                    let kar = kindToKArgs t Refl (Is ks) ld hk eqSp
                                     in case recognizeLogicalKArgs0At fuel sig g ts ks [] kar of
                                            Nothing -> Nothing
                                            Just lkar -> Just (LKConApp (Is d) (Is ts) ld lkar)
                        MkCoDecl _ _ -> Nothing
                        MkFamilyDecl _ _ _ -> Nothing
        Reveal IsCastSpine _ -> Nothing
        Reveal NoConSpine _ -> Nothing

-- | Recognize a Level-0 'LogicalKind sig g L0 t KType' derivation from kernel 'HasKind'.
recognizeLogicalKind0 ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalKind sig g L0 t KType)
recognizeLogicalKind0 sig g t hk = recognizeLogicalKind0At (tySize t) sig g t hk

recognizeLogicalRuntime0 ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    RuntimeType sig g t ->
    Maybe (LogicalRuntimeType sig g L0 t)
recognizeLogicalRuntime0 sig g t (LiftedResult hk) = case recognizeLogicalKind0 sig g t hk of
    Nothing -> Nothing
    Just lk -> Just (LLiftedResult lk)
recognizeLogicalRuntime0 _ _ (TPrim _) PrimitiveResult = Just LPrimitiveResult
recognizeLogicalRuntime0 _ _ _ (SoloResult _) = Nothing

-- | Context witness storing kernel kinding for every term/retained binder (used to lift 'HasType' to 'LogicalHasType').
type CtxKindOk :: Sig -> List Entry -> Type
data CtxKindOk sig g where
    CKONil :: CtxKindOk sig []
    CKOTerm :: HasKind sig g a KType -> CtxKindOk sig g -> CtxKindOk sig (ETerm a : g)
    CKOTermPrim :: CtxKindOk sig g -> CtxKindOk sig (ETerm (TPrim p) : g)
    CKORet :: HasKind sig g a KType -> CtxKindOk sig g -> CtxKindOk sig (ERet a : g)
    CKOTypeR :: HasKind sig g a KType -> CtxKindOk sig g -> CtxKindOk sig (ETypeR a : g)
    CKOType :: CtxKindOk sig g -> CtxKindOk sig (EType k : g)
    CKOCoer :: CtxKindOk sig g -> CtxKindOk sig (ECoer t1 t2 : g)
    CKOCoerR :: CtxKindOk sig g -> CtxKindOk sig (ECoerR t1 t2 : g)

lookupEntryVal :: foreach (g :: List Entry) (x :: Nat) -> LookupEntry g x en -> Is en
lookupEntryVal (en : _) Zero EHere = Is (shiftEntry Zero en)
lookupEntryVal (_ : rest) (Succ x) (EThere l) = case lookupEntryVal rest x l of
    Is en -> Is (shiftEntry Zero en)
lookupEntryVal [] _ l = case l of {}

weakenRuntime ::
    foreach (sig :: Sig) (ent :: Entry) (g :: List Entry) (b :: Ty) (a :: Ty) ->
    Maybe (LogicalRuntimeType sig g L0 b) ->
    (shiftTy Zero b :~: a) ->
    Maybe (LogicalRuntimeType sig (ent : g) L0 a)
weakenRuntime _ _ _ _ _ Nothing _ = Nothing
weakenRuntime sig ent g b a (Just (LLiftedResult lk)) Refl =
    case recognizeLogicalKind0 sig (ent : g) a (kindWk sig Zero g b InsZ (logicalToHasKind sig lk)) of
        Nothing -> Nothing
        Just lk' -> Just (LLiftedResult lk')
weakenRuntime _ _ _ _ _ (Just LPrimitiveResult) Refl = Just LPrimitiveResult

weakenLogicalKind0 ::
    foreach (sig :: Sig) (ent :: Entry) (g :: List Entry) (b :: Ty) (a :: Ty) ->
    Maybe (LogicalKind sig g L0 b KType) ->
    (shiftTy Zero b :~: a) ->
    Maybe (LogicalKind sig (ent : g) L0 a KType)
weakenLogicalKind0 _ _ _ _ _ Nothing _ = Nothing
weakenLogicalKind0 sig ent g b a (Just lk) Refl =
    recognizeLogicalKind0 sig (ent : g) a (kindWk sig Zero g b InsZ (logicalToHasKind sig lk))

lookupCtxTermKind ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (a :: Ty) ->
    CtxKindOk sig g ->
    LookupEntry g x (ETerm a) ->
    Maybe (LogicalRuntimeType sig g L0 a)
lookupCtxTermKind _ [] _ _ _ l = case l of {}
lookupCtxTermKind sig (ent : rest) Zero a cko EHere = case cko of
    CKOTerm ka _ -> case Is ent of
        Is (ETerm a0) ->
            case recognizeLogicalKind0 sig (ETerm a0 : rest) a (kindWk sig Zero rest a0 InsZ ka) of
                Nothing -> Nothing
                Just lka -> Just (LLiftedResult lka)
    CKOTermPrim _ -> Just LPrimitiveResult
lookupCtxTermKind sig (ent : rest) (Succ x) a cko (EThere l) =
    case lookupEntryVal rest x l of
        Is (ETerm b) -> case cko of
            CKOTerm _ r -> weakenRuntime sig ent rest b a (lookupCtxTermKind sig rest x b r l) Refl
            CKOTermPrim r -> weakenRuntime sig ent rest b a (lookupCtxTermKind sig rest x b r l) Refl
            CKORet _ r -> weakenRuntime sig ent rest b a (lookupCtxTermKind sig rest x b r l) Refl
            CKOTypeR _ r -> weakenRuntime sig ent rest b a (lookupCtxTermKind sig rest x b r l) Refl
            CKOType r -> weakenRuntime sig ent rest b a (lookupCtxTermKind sig rest x b r l) Refl
            CKOCoer r -> weakenRuntime sig ent rest b a (lookupCtxTermKind sig rest x b r l) Refl
            CKOCoerR r -> weakenRuntime sig ent rest b a (lookupCtxTermKind sig rest x b r l) Refl

lookupCtxRetKind ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (a :: Ty) ->
    CtxKindOk sig g ->
    LookupEntry g x (ERet a) ->
    Maybe (LogicalKind sig g L0 a KType)
lookupCtxRetKind _ [] _ _ _ l = case l of {}
lookupCtxRetKind sig (ent : rest) Zero a cko EHere = case cko of
    CKORet ka _ -> case Is ent of
        Is (ERet a0) -> recognizeLogicalKind0 sig (ERet a0 : rest) a (kindWk sig Zero rest a0 InsZ ka)
lookupCtxRetKind sig (ent : rest) (Succ x) a cko (EThere l) =
    case lookupEntryVal rest x l of
        Is (ERet b) -> case cko of
            CKOTerm _ r -> weakenLogicalKind0 sig ent rest b a (lookupCtxRetKind sig rest x b r l) Refl
            CKOTermPrim r -> weakenLogicalKind0 sig ent rest b a (lookupCtxRetKind sig rest x b r l) Refl
            CKORet _ r -> weakenLogicalKind0 sig ent rest b a (lookupCtxRetKind sig rest x b r l) Refl
            CKOTypeR _ r -> weakenLogicalKind0 sig ent rest b a (lookupCtxRetKind sig rest x b r l) Refl
            CKOType r -> weakenLogicalKind0 sig ent rest b a (lookupCtxRetKind sig rest x b r l) Refl
            CKOCoer r -> weakenLogicalKind0 sig ent rest b a (lookupCtxRetKind sig rest x b r l) Refl
            CKOCoerR r -> weakenLogicalKind0 sig ent rest b a (lookupCtxRetKind sig rest x b r l) Refl

lookupCtxTypeRKind ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (a :: Ty) ->
    CtxKindOk sig g ->
    LookupEntry g x (ETypeR a) ->
    Maybe (LogicalKind sig g L0 a KType)
lookupCtxTypeRKind _ [] _ _ _ l = case l of {}
lookupCtxTypeRKind sig (ent : rest) Zero a cko EHere = case cko of
    CKOTypeR ka _ -> case Is ent of
        Is (ETypeR a0) -> recognizeLogicalKind0 sig (ETypeR a0 : rest) a (kindWk sig Zero rest a0 InsZ ka)
lookupCtxTypeRKind sig (ent : rest) (Succ x) a cko (EThere l) =
    case lookupEntryVal rest x l of
        Is (ETypeR b) -> case cko of
            CKOTerm _ r -> weakenLogicalKind0 sig ent rest b a (lookupCtxTypeRKind sig rest x b r l) Refl
            CKOTermPrim r -> weakenLogicalKind0 sig ent rest b a (lookupCtxTypeRKind sig rest x b r l) Refl
            CKORet _ r -> weakenLogicalKind0 sig ent rest b a (lookupCtxTypeRKind sig rest x b r l) Refl
            CKOTypeR _ r -> weakenLogicalKind0 sig ent rest b a (lookupCtxTypeRKind sig rest x b r l) Refl
            CKOType r -> weakenLogicalKind0 sig ent rest b a (lookupCtxTypeRKind sig rest x b r l) Refl
            CKOCoer r -> weakenLogicalKind0 sig ent rest b a (lookupCtxTypeRKind sig rest x b r l) Refl
            CKOCoerR r -> weakenLogicalKind0 sig ent rest b a (lookupCtxTypeRKind sig rest x b r l) Refl

recognizeLogicalSlotsWithCtx ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    CtxKindOk sig g ->
    SlotsOk sig g slots xs kos es env ->
    Maybe (LogicalSlotsOk sig g slots xs kos es env)
recognizeLogicalSlotsWithCtx _ _ [] [] [] [] _ _ SlotsNil = Just LSlotsNil
recognizeLogicalSlotsWithCtx sig g (SEx (KTy _) : slots) (x : xs) kos es env cko (SlotsEx kx rest) =
    case recognizeLogicalSlotsWithCtx sig g slots xs kos es (ArgTy x : env) cko rest of
        Nothing -> Nothing
        Just lrest -> Just (LSlotsExIdx kx lrest)
recognizeLogicalSlotsWithCtx _ _ (SEx _ : _) _ _ _ _ _ (SlotsEx _ _) = Nothing
recognizeLogicalSlotsWithCtx sig g (SEq _ : slots) xs (RANom ko : kos) es env cko (SlotsEq kco rest) =
    case recognizeLogicalSlotsWithCtx sig g slots xs kos es (ArgCo ko : env) cko rest of
        Nothing -> Nothing
        Just lrest -> Just (LSlotsEq kco lrest)
recognizeLogicalSlotsWithCtx sig g (SEqR _ : slots) xs (RARep _ : kos) es env cko (SlotsEqR kco rest) =
    case recognizeLogicalSlotsWithCtx sig g slots xs kos es env cko rest of
        Nothing -> Nothing
        Just lrest -> Just (LSlotsEqR kco lrest)
recognizeLogicalSlotsWithCtx _ _ (SSizeOrd _ _ _ _ : _) _ _ _ _ _ (SlotsSizeOrd _ _) = Nothing
recognizeLogicalSlotsWithCtx sig g (SPrimField p : slots) xs kos (e : es) env cko (SlotsPrim de rest) =
    case recognizeLogicalHasTypeWithCtx sig g e (TPrim p) cko de of
        Nothing -> Nothing
        Just lde -> case recognizeLogicalSlotsWithCtx sig g slots xs kos es env cko rest of
            Nothing -> Nothing
            Just lrest -> Just (LSlotsPrim lde lrest)
recognizeLogicalSlotsWithCtx sig g (SField _ f : slots) xs kos (e : es) env cko (SlotsField de rest) =
    case recognizeLogicalHasTypeWithCtx sig g e (substParamsD Zero env f) cko de of
        Nothing -> Nothing
        Just lde -> case recognizeLogicalSlotsWithCtx sig g slots xs kos es (ArgTy (reflect e) : env) cko rest of
            Nothing -> Nothing
            Just lrest -> Just (LSlotsField lde lrest)

recognizeLogicalAltsWithCtx ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    CtxKindOk sig g ->
    AltsOk sig g q alts cs ts r ->
    Maybe (LogicalAltsOk sig g q alts cs ts r)
recognizeLogicalAltsWithCtx _ _ _ [] [] _ _ _ AltsNil = Just LAltsNil
recognizeLogicalAltsWithCtx sig g q (alt : alts) (MkCon _ : cs) ts r cko (AltsCons sm d rest) =
    case typeOfD sig g alt d of
        Is altTyW -> case recognizeLogicalHasTypeWithCtx sig g alt altTyW cko d of
            Nothing -> Nothing
            Just ld -> case recognizeLogicalAltsWithCtx sig g q alts cs ts r cko rest of
                Nothing -> Nothing
                Just lrest -> Just (LAltsCons sm ld lrest)

recognizeLogicalAltsRWithCtx ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    CtxKindOk sig g ->
    AltsROk sig g q alts cs ts i d j r ->
    Maybe (LogicalAltsROk sig g q alts cs ts i d j r)
recognizeLogicalAltsRWithCtx _ _ _ [] [] _ _ _ _ _ _ AltsRNil = Just LAltsRNil
recognizeLogicalAltsRWithCtx sig g q (alt : alts) (MkCon _ : cs) ts i d j r cko (AltsRCons fo fm da rest) =
    case typeOfD sig g alt da of
        Is altTyW ->
            case recognizeLogicalHasTypeWithCtx sig g alt altTyW cko da of
                Nothing -> Nothing
                Just lda -> case recognizeLogicalAltsRWithCtx sig g q alts cs ts i d (Succ j) r cko rest of
                    Nothing -> Nothing
                    Just lrest -> Just (LAltsRCons fo fm lda lrest)

recognizeLogicalHasTypeWithCtx ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    CtxKindOk sig g ->
    HasType sig g e ty ->
    Maybe (LogicalHasType sig g L0 e ty)
recognizeLogicalHasTypeWithCtx sig g (EVar x) a cko (TyVar l) =
    case lookupCtxTermKind sig g x a cko l of
        Nothing -> Nothing
        Just lrt -> Just (LTyVar l lrt)
recognizeLogicalHasTypeWithCtx sig g (EVar x) a cko (TyVarR l) =
    case lookupCtxRetKind sig g x a cko l of
        Nothing -> Nothing
        Just lk -> Just (LTyVarR l lk)
recognizeLogicalHasTypeWithCtx sig g (EVar x) a cko (TyVarTR l) =
    case lookupCtxTypeRKind sig g x a cko l of
        Nothing -> Nothing
        Just lk -> Just (LTyVarTR l lk)
recognizeLogicalHasTypeWithCtx _ _ (EMatch _) TMatchability _ TyMatch = Just LTyMatch
recognizeLogicalHasTypeWithCtx _ _ (ELit _) _ _ TyLit = Just LTyLit
recognizeLogicalHasTypeWithCtx sig g (ELam _ _ a body) _ cko (TyLam kmp ka dBody fr) =
    case recognizeLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ETerm a : g) body dBody of
            Is b -> case recognizeLogicalHasTypeWithCtx sig (ETerm a : g) body b (CKOTerm ka cko) dBody of
                Nothing -> Nothing
                Just ldBody -> Just (LTyLam kmp lka ldBody fr)
recognizeLogicalHasTypeWithCtx sig g (ELamR _ _ _ a body) _ cko (TyLamR kmp ka kb dBody) =
    case recognizeLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ERet a : g) body dBody of
            Is b -> case recognizeLogicalKind0 sig (ERet a : g) b kb of
                Nothing -> Nothing
                Just lkb -> case recognizeLogicalHasTypeWithCtx sig (ERet a : g) body b (CKORet ka cko) dBody of
                    Nothing -> Nothing
                    Just ldBody -> Just (LTyLamR kmp lka lkb ldBody)
recognizeLogicalHasTypeWithCtx sig g (EApp f arg) _ cko (TyApp df dArg) =
    case typeOfD sig g f df of
        Is fTy -> case typeOfD sig g arg dArg of
            Is aTy -> case recognizeLogicalHasTypeWithCtx sig g f fTy cko df of
                Nothing -> Nothing
                Just ldf -> case recognizeLogicalHasTypeWithCtx sig g arg aTy cko dArg of
                    Nothing -> Nothing
                    Just ldArg -> Just (LTyApp ldf ldArg)
recognizeLogicalHasTypeWithCtx sig g (EApp f arg) _ cko (TyAppR df dArg) =
    case typeOfD sig g f df of
        Is fTy -> case typeOfD sig g arg dArg of
            Is aTy -> case recognizeLogicalHasTypeWithCtx sig g f fTy cko df of
                Nothing -> Nothing
                Just ldf -> case recognizeLogicalHasTypeWithCtx sig g arg aTy cko dArg of
                    Nothing -> Nothing
                    Just ldArg -> Just (LTyAppR ldf ldArg)
recognizeLogicalHasTypeWithCtx sig g (ETLam _ (KTy (TPrim p)) body) _ cko (TyTLam WfKPrimIndex kb dBody) =
    case typeOfD sig (EType (KTy (TPrim p)) : g) body dBody of
        Is b -> case recognizeLogicalKind0 sig (EType (KTy (TPrim p)) : g) b kb of
            Nothing -> Nothing
            Just lkb -> case recognizeLogicalHasTypeWithCtx sig (EType (KTy (TPrim p)) : g) body b (CKOType cko) dBody of
                Nothing -> Nothing
                Just ldBody -> Just (LTyTLamIdx LWIKPrim lkb ldBody)
recognizeLogicalHasTypeWithCtx sig g (ETLam _ (KTy a) body) _ cko (TyTLam (WfKTy ka) kb dBody) =
    case recognizeLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (EType (KTy a) : g) body dBody of
            Is b -> case recognizeLogicalKind0 sig (EType (KTy a) : g) b kb of
                Nothing -> Nothing
                Just lkb -> case recognizeLogicalHasTypeWithCtx sig (EType (KTy a) : g) body b (CKOType cko) dBody of
                    Nothing -> Nothing
                    Just ldBody -> Just (LTyTLamIdx (LWIKTy lka) lkb ldBody)
recognizeLogicalHasTypeWithCtx _ _ (ETLam _ _ _) _ _ (TyTLam _ _ _) = Nothing
recognizeLogicalHasTypeWithCtx sig g (ETApp f _) _ cko (TyTApp df kt) =
    case typeOfD sig g f df of
        Is fTy -> case fTy of
            TAll _ _ (KTy _) _ -> case recognizeLogicalHasTypeWithCtx sig g f fTy cko df of
                Nothing -> Nothing
                Just ldf -> Just (LTyTAppIdx ldf kt)
            _ -> Nothing
recognizeLogicalHasTypeWithCtx sig g (ECoLam t1 t2 body) _ cko (TyCoLam k1 k2 kb dBody) =
    case kindOfD sig g t1 k1 of
        Is ki1 -> case kindOfD sig g t2 k2 of
            Is ki2 -> case eqKind ki1 ki2 of
                Nothing -> Nothing
                Just Refl -> case typeOfD sig (ECoer t1 t2 : g) body dBody of
                    Is b -> case recognizeLogicalKind0 sig (ECoer t1 t2 : g) b kb of
                        Nothing -> Nothing
                        Just lkb -> case recognizeLogicalHasTypeWithCtx sig (ECoer t1 t2 : g) body b (CKOCoer cko) dBody of
                            Nothing -> Nothing
                            Just ldBody -> Just (LTyCoLam k1 k2 lkb ldBody)
recognizeLogicalHasTypeWithCtx sig g (ECoLamR t1 t2 body) _ cko (TyCoLamR k1 k2 kb dBody) =
    case typeOfD sig (ECoerR t1 t2 : g) body dBody of
        Is b -> case recognizeLogicalKind0 sig (ECoerR t1 t2 : g) b kb of
            Nothing -> Nothing
            Just lkb -> case recognizeLogicalHasTypeWithCtx sig (ECoerR t1 t2 : g) body b (CKOCoerR cko) dBody of
                Nothing -> Nothing
                Just ldBody -> Just (LTyCoLamR k1 k2 lkb ldBody)
recognizeLogicalHasTypeWithCtx sig g (ECoApp f _) _ cko (TyCoApp df dco) =
    case typeOfD sig g f df of
        Is fTy -> case recognizeLogicalHasTypeWithCtx sig g f fTy cko df of
            Nothing -> Nothing
            Just ldf -> Just (LTyCoApp ldf dco)
recognizeLogicalHasTypeWithCtx sig g (ECoAppR f _) _ cko (TyCoAppR df drco) =
    case typeOfD sig g f df of
        Is fTy -> case recognizeLogicalHasTypeWithCtx sig g f fTy cko df of
            Nothing -> Nothing
            Just ldf -> Just (LTyCoAppR ldf drco)
recognizeLogicalHasTypeWithCtx sig g (ECast e _) t2 cko (TyCast de dco kt2) =
    case typeOfD sig g e de of
        Is t1 -> case recognizeLogicalHasTypeWithCtx sig g e t1 cko de of
            Nothing -> Nothing
            Just lde -> case recognizeLogicalKind0 sig g t2 kt2 of
                Nothing -> Nothing
                Just lkt2 -> Just (LTyCast lde dco lkt2)
recognizeLogicalHasTypeWithCtx sig g (ECastR e _) t2 cko (TyCastR de drco kt2) =
    case typeOfD sig g e de of
        Is t1 -> case recognizeLogicalHasTypeWithCtx sig g e t1 cko de of
            Nothing -> Nothing
            Just lde -> case recognizeLogicalKind0 sig g t2 kt2 of
                Nothing -> Nothing
                Just lkt2 -> Just (LTyCastR lde drco lkt2)
recognizeLogicalHasTypeWithCtx sig g (ECon _ _ ts _ xs kos es) _ cko (TyCon ld lc kar sok) = case ld of
    LookupAlg _ AlgCo -> Nothing
    LookupAlg ld' AlgInd -> case lookupVal sig ld' of
        Is (MkDecl ks cs) -> case lookupVal cs lc of
            Is (MkCon slots) -> case recognizeLogicalKArgs0 sig g ts ks [] kar of
                Nothing -> Nothing
                Just lkar -> case recognizeLogicalSlotsWithCtx sig g slots xs kos es (tyArgs (revTys ts)) cko sok of
                    Nothing -> Nothing
                    Just lsok -> Just (LTyCon ld' lc lkar lsok)
recognizeLogicalHasTypeWithCtx sig g (ECaseMatch e r m u) _ cko (TyCaseMatch de rt dm du) =
    case recognizeLogicalHasTypeWithCtx sig g e TMatchability cko de of
        Nothing -> Nothing
        Just lde -> case recognizeLogicalRuntime0 sig g r rt of
            Nothing -> Nothing
            Just lrt -> case recognizeLogicalHasTypeWithCtx sig g m r cko dm of
                Nothing -> Nothing
                Just ldm -> case recognizeLogicalHasTypeWithCtx sig g u r cko du of
                    Nothing -> Nothing
                    Just ldu -> Just (LTyCaseMatch lde lrt ldm ldu)
recognizeLogicalHasTypeWithCtx sig g (ECase q e r alts) _ cko (TyCase kq de ld kar rt aok) = case ld of
    LookupAlg _ AlgCo -> Nothing
    LookupAlg ld' AlgInd -> case typeOfD sig g e de of
        it@(Is eTy) -> case conPartsKArgs ld' it kar of
            Is2 _ ts -> case lookupVal sig ld' of
                Is (MkDecl ks cs) -> case recognizeLogicalHasTypeWithCtx sig g e eTy cko de of
                    Nothing -> Nothing
                    Just lde -> case recognizeLogicalKArgs0 sig g ts ks [] kar of
                        Nothing -> Nothing
                        Just lkar -> case recognizeLogicalRuntime0 sig g r rt of
                            Nothing -> Nothing
                            Just lrt -> case recognizeLogicalAltsWithCtx sig g q alts cs ts r cko aok of
                                Nothing -> Nothing
                                Just laok -> Just (LTyCase kq lde ld' lkar lrt laok)
recognizeLogicalHasTypeWithCtx sig g (ECaseR q i e _ r alts) _ cko (TyCaseR kq de ki dco ld kar kr aok) = case ld of
    LookupAlg _ AlgCo -> Nothing
    LookupAlg ld' AlgInd -> case typeOfD sig g e de of
        it@(Is eTy) -> case conPartsKArgs ld' it kar of
            Is2 d ts -> case lookupVal sig ld' of
                Is (MkDecl ks cs) -> case recognizeLogicalHasTypeWithCtx sig g e eTy cko de of
                    Nothing -> Nothing
                    Just lde -> case recognizeLogicalKArgs0 sig g ts ks [] kar of
                        Nothing -> Nothing
                        Just lkar -> case recognizeLogicalKind0 sig g r kr of
                            Nothing -> Nothing
                            Just lkr -> case recognizeLogicalAltsRWithCtx sig g q alts cs ts i d Zero r cko aok of
                                Nothing -> Nothing
                                Just laok -> Just (LTyCaseR kq lde ki dco ld' lkar lkr laok)
recognizeLogicalHasTypeWithCtx sig g (ELet _ a e b) _ cko (TyLet kmp ka de db fr letIdxOk) =
    case recognizeLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case recognizeLogicalHasTypeWithCtx sig g e a cko de of
            Nothing -> Nothing
            Just lde -> case typeOfD sig (ETerm a : g) b db of
                Is r -> case recognizeLogicalHasTypeWithCtx sig (ETerm a : g) b r (CKOTerm ka cko) db of
                    Nothing -> Nothing
                    Just ldb -> Just (LTyLet kmp lka lde ldb fr letIdxOk)
recognizeLogicalHasTypeWithCtx _ _ _ _ _ _ = Nothing

-- | Lift a closed kernel 'HasType sig [] e ty' derivation into Level-0 'LogicalHasType sig [] L0 e ty'.
recognizeLogicalHasType0 ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    HasType sig [] e ty ->
    Maybe (LogicalHasType sig [] L0 e ty)
recognizeLogicalHasType0 sig e ty dh = recognizeLogicalHasTypeWithCtx sig [] e ty CKONil dh

{- Note [Recognizing a fixed point at the head of a binding]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'recognizeLogicalBinding' gives 'LTyFixNat' (PLAN.md, Slice 15, D1, step
4a) when the derivation of a binding is 'TyFix'. Other derivations go to
'recognizeLogicalHasTypeWithCtx'.

'natFixParts' ("DHCore.Dep.Logical.FixShape") finds the parts of the term,
and 'fixArrow' finds the parts of its type. The recognizer trusts neither:
'eqE' checks that the term is 'natFixN' of the parts, and 'eqTy' checks that
the type is the arrow type of the rule. 'checkNatDecl' checks the
datatype.

'TyFix' types the branches with the recursive binder in scope, so the
derivation has no typing of @z@ and @s@ in the contexts of the rule. 'synth'
types them again in those contexts. Then 'recognizeLogicalHasTypeWithCtx'
recognizes them. That function does not call 'recognizeLogicalBinding', so
the recursion goes in one direction, and the size-change test of the
compiler needs no new measure.

Coverage gap: a fixed point that is not at the head of the binding (in a
branch, in an argument, or in a local @let@) fails closed.
-}

{- | Recognize the derivation of a binding in a context. A fixed point at the
head of the binding can give 'LTyFixNat'. See
Note [Recognizing a fixed point at the head of a binding].
-}
recognizeLogicalBinding ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    HasType sig g e ty ->
    Maybe (LogicalHasType sig g L0 e ty)
recognizeLogicalBinding sig cr g e ty d = case ctxKindOk sig cr g of
    Nothing -> Nothing
    Just cko -> case d of
        TyFix ka _ -> case recognizeFixNat sig cr g e ty cko ka d of
            Just proof -> Just proof
            Nothing -> case recognizeFixNatR sig cr g e ty cko ka d of
                Just proof -> Just proof
                Nothing -> recognizeFixData sig cr g e ty ka d
        _ -> recognizeLogicalHasTypeWithCtx sig g e ty cko d

{- Note [Local Nat proof recognition]
The linked closure can bind a checked Nat fix in an ordinary let or pass it
through a transparent value and equation wrapper. Follow these wrappers and
the project lambda, application and cast. A fixed point must satisfy one of
the existing Nat rules. Those rules still use the ordinary logical recognizer
for the synthesized branch premises.

Keep the closure traversal separate from that recognizer. The traversal calls
the existing fixed-point recognizers in one direction. They re-synthesize the
branch premises and do not call the closure traversal.
-}

-- | Recognize a linked Nat proof in a checked context.
recognizeLogicalNatClosure ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    HasType sig g e ty ->
    Maybe (LogicalHasType sig g L0 e ty)
recognizeLogicalNatClosure sig cr g e ty typed = case ctxKindOk sig cr g of
    Nothing -> Nothing
    Just cko -> recognizeNatClosureBody sig cr g e ty cko typed

-- | Traverse the checked wrappers that can enclose a structural Nat proof.
recognizeNatClosureBody ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    CtxKindOk sig g ->
    HasType sig g e ty ->
    Maybe (LogicalHasType sig g L0 e ty)
recognizeNatClosureBody sig cr g e@(EFix _ _) ty cko d@(TyFix ka _) =
    case recognizeFixNat sig cr g e ty cko ka d of
        Just proof -> Just proof
        Nothing -> recognizeFixNatR sig cr g e ty cko ka d
recognizeNatClosureBody sig cr g (ELamR _ _ _ a body) _ cko (TyLamR kmp ka kb dBody) =
    case recognizeLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ERet a : g) body dBody of
            Is b -> case recognizeLogicalKind0 sig (ERet a : g) b kb of
                Nothing -> Nothing
                Just lkb -> case recognizeNatClosureBody sig cr (ERet a : g) body b (CKORet ka cko) dBody of
                    Nothing -> Nothing
                    Just ldBody -> Just (LTyLamR kmp lka lkb ldBody)
recognizeNatClosureBody sig cr g (EApp f arg) _ cko (TyAppR df dArg) =
    case typeOfD sig g f df of
        Is fTy -> case typeOfD sig g arg dArg of
            Is aTy -> case recognizeNatClosureBody sig cr g f fTy cko df of
                Nothing -> Nothing
                Just ldf -> case recognizeNatClosureBody sig cr g arg aTy cko dArg of
                    Nothing -> Nothing
                    Just ldArg -> Just (LTyAppR ldf ldArg)
recognizeNatClosureBody sig cr g (ECoLam t1 t2 body) _ cko (TyCoLam k1 k2 kb dBody) =
    case kindOfD sig g t1 k1 of
        Is ki1 -> case kindOfD sig g t2 k2 of
            Is ki2 -> case eqKind ki1 ki2 of
                Nothing -> Nothing
                Just Refl -> case typeOfD sig (ECoer t1 t2 : g) body dBody of
                    Is b -> case recognizeLogicalKind0 sig (ECoer t1 t2 : g) b kb of
                        Nothing -> Nothing
                        Just lkb -> case recognizeNatClosureBody sig cr (ECoer t1 t2 : g) body b (CKOCoer cko) dBody of
                            Nothing -> Nothing
                            Just ldBody -> Just (LTyCoLam k1 k2 lkb ldBody)
recognizeNatClosureBody sig cr g (ECoApp f _) _ cko (TyCoApp df dco) =
    case typeOfD sig g f df of
        Is fTy -> case recognizeNatClosureBody sig cr g f fTy cko df of
            Nothing -> Nothing
            Just ldf -> Just (LTyCoApp ldf dco)
recognizeNatClosureBody sig cr g (ECastR e _) t2 cko (TyCastR de drco kt2) =
    case typeOfD sig g e de of
        Is t1 -> case recognizeNatClosureBody sig cr g e t1 cko de of
            Nothing -> Nothing
            Just lde -> case recognizeLogicalKind0 sig g t2 kt2 of
                Nothing -> Nothing
                Just lkt2 -> Just (LTyCastR lde drco lkt2)
recognizeNatClosureBody sig cr g (ELet _ a e b) _ cko (TyLet kmp ka de db fr letIdxOk) =
    case recognizeLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case recognizeNatClosureBody sig cr g e a cko de of
            Nothing -> Nothing
            Just lde -> case typeOfD sig (ETerm a : g) b db of
                Is r -> case recognizeNatClosureBody sig cr (ETerm a : g) b r (CKOTerm ka cko) db of
                    Nothing -> Nothing
                    Just ldb -> Just (LTyLet kmp lka lde ldb fr letIdxOk)
recognizeNatClosureBody sig _ g e ty cko d = recognizeLogicalHasTypeWithCtx sig g e ty cko d

-- | 'LTyFixNat' for a fixed point. See Note [Recognizing a fixed point at the head of a binding].
recognizeFixNat ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    CtxKindOk sig g ->
    HasKind sig g ty KType ->
    HasType sig g e ty ->
    Maybe (LogicalHasType sig g L0 e ty)
recognizeFixNat sig cr g e ty cko ka d = case natFixParts e of
    Nothing -> Nothing
    Just (MkNatFixParts dn a tm mp bs q r z tm2 mp2 a2 s) -> case fixArrow bs ty of
        Nothing -> Nothing
        Just (MkFixArrow tmA mfA mpA cbs rB) -> case eqE (natFixN dn a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) e of
            Nothing -> Nothing
            Just Refl -> case eqTy (S.TArr tmA mfA mpA (TCon dn) (arrsTy cbs rB)) ty of
                Nothing -> Nothing
                Just Refl -> case lookupAt sig dn of
                    Nothing -> Nothing
                    Just (Found decl ld) -> case decl of
                        MkDecl ks cs -> case checkNatDecl dn ks cs of
                            Nothing -> Nothing
                            Just (MkIsNatDecl (Is m)) -> case recognizeLogicalKind0 sig g ty ka of
                                Nothing -> Nothing
                                Just kF -> case checkKind sig cr g (TCon dn) KType of
                                    Nothing -> Nothing
                                    Just kx -> case telKindOk sig cr (telLift (Succ Zero) cbs) (ETerm (TCon dn) : g) (CKOTerm kx cko) of
                                        Nothing -> Nothing
                                        Just ckoZ -> case synth sig cr (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon dn) : g)) z of
                                            Nothing -> Nothing
                                            Just (Synth zTy dz) -> case eqTy zTy (S.shiftTyN (Succ (lamsLen Zero cbs)) rB) of
                                                Nothing -> Nothing
                                                Just Refl -> case recognizeLogicalHasTypeWithCtx sig (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon dn) : g)) z zTy ckoZ dz of
                                                    Nothing -> Nothing
                                                    Just lz -> case checkKind sig cr (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon dn) : g)) (TCon dn) KType of
                                                        Nothing -> Nothing
                                                        Just kp -> case checkKind sig cr (ETerm (TCon dn) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon dn) : g)) (S.shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) KType of
                                                            Nothing -> Nothing
                                                            Just kih -> case synth sig cr (ETerm (S.shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon dn) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon dn) : g)) s of
                                                                Nothing -> Nothing
                                                                Just (Synth sTy ds) -> case eqTy sTy (S.shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) of
                                                                    Nothing -> Nothing
                                                                    Just Refl -> case recognizeLogicalHasTypeWithCtx sig (ETerm (S.shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon dn) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon dn) : g)) s sTy (CKOTerm kih (CKOTerm kp ckoZ)) ds of
                                                                        Nothing -> Nothing
                                                                        Just ls -> Just (LTyFixNat (Is dn) (Is m) (Is a) (Is tm) (Is mp) (Is cbs) (Is rB) (Is q) (Is r) (Is z) (Is tm2) (Is mp2) (Is a2) (Is s) (Is tmA) (Is mfA) (Is mpA) ld d kF lz ls)
                        MkNewDecl _ _ -> Nothing
                        MkCoDecl _ _ -> Nothing
                        MkFamilyDecl _ _ _ -> Nothing

-- | Recheck the canonical form and every branch premise of an ordinary fixed point.
recognizeFixData ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    HasKind sig g ty KType ->
    HasType sig g e ty ->
    Maybe (LogicalHasType sig g L0 e ty)
recognizeFixData sig cr g e ty@(S.TArr _ _ _ domain _) kf df = do
    MkDataFixParts a dom tm mp bs q r alts <- dataFixParts sig e
    MkFixArrow tmA mfA mpA cbs b <- fixArrow bs ty
    Refl <- eqTy ty (S.TArr tmA mfA mpA domain (arrsTy cbs b))
    let sourceBs = telLift (Succ Zero) cbs
    Refl <- eqE (dataFix a dom tm mp sourceBs q r alts) e
    case reveal (tConSpine domain) of
        Reveal (IsConSpine d ts) sp -> case tConSpineSound domain sp of
            Refl -> case lookupAt sig d of
                Just (Found (MkDecl ks cs) ld) -> do
                    shape <- checkFixAltsShape d domain (lamsLen Zero cbs) cs alts
                    lf <- recognizeLogicalKind0 sig g ty kf
                    ka <- checkKind sig cr g domain KType
                    let kar = kindToKArgs domain Refl (Is ks) ld ka sp
                        ctx = telCtx sourceBs (ETerm domain : g)
                    lka <- recognizeLogicalKArgs0 sig g ts ks [] kar
                    premises <- recognizeStructuralPremises sig cr ctx (lamsLen (Succ Zero) cbs) (arrsTy cbs b) b alts
                    pure (LTyFixData (Is d) (Is ks) (Is ts) (Is cbs) (Is b) (Is a) (Is dom) (Is tm) (Is mp) (Is q) (Is r) (Is alts) (Is tmA) (Is mfA) (Is mpA) ld df lf lka shape premises)
                _ -> Nothing
        _ -> Nothing
recognizeFixData _ _ _ _ _ _ _ = Nothing

-- | Check each field binder's logical kind in the original branch context.
recognizeStructuralFields ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (bs :: List LamB) ->
    Maybe (FieldKinds sig g bs)
recognizeStructuralFields _ _ _ [] = Just FieldKindsEnd
recognizeStructuralFields sig cr g (MkLamB _ _ a : bs) = do
    ka <- checkKind sig cr g a KType
    la <- recognizeLogicalKind0 sig g a ka
    rest <- recognizeStructuralFields sig cr (ETerm a : g) bs
    pure (FieldKindsCons (LLiftedResult la) rest)

-- | Typecheck the branch bodies with typed fields and one result per selected call.
recognizeStructuralPremises ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (base :: Nat) (recursive :: Ty) (result :: Ty) (alts :: List DataFixAlt) ->
    Maybe (DataPremises (FieldKinds sig) (LogicalBranch sig) base recursive result g alts)
recognizeStructuralPremises _ _ _ _ _ _ [] = Just PremisesEnd
recognizeStructuralPremises sig cr g base recursive result (MkDataFixAlt bs ps e : as) = do
    fields <- recognizeStructuralFields sig cr g bs
    let depth = lamsLen base bs
        ihs = positionCount ps
        ctx = ihContext depth recursive ihs (telCtx bs g)
        expected = S.shiftTyN (plus ihs depth) result
    cko <- ctxKindOk sig cr ctx
    Synth actual de <- synth sig cr ctx e
    case eqTy actual expected of
        Nothing -> Nothing
        Just Refl -> do
            le <- recognizeLogicalHasTypeWithCtx sig ctx e expected cko de
            tailProof <- recognizeStructuralPremises sig cr g base recursive result as
            pure (PremiseCons fields (LogicalBranch le) tailProof)

-- | Recognize the retained fixed point at the head of a checked binding.
recognizeFixNatR ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    CtxKindOk sig g ->
    HasKind sig g ty KType ->
    HasType sig g e ty ->
    Maybe (LogicalHasType sig g L0 e ty)
recognizeFixNatR sig cr g e ty cko ka d = case natFixPartsR e of
    Nothing -> Nothing
    Just (MkNatFixPartsR dn a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s) -> case fixPi bs ty of
        Nothing -> Nothing
        Just (MkFixPi tmA visA mpA cbs rB) -> case eqE (natFixR dn a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) e of
            Nothing -> Nothing
            Just Refl -> case eqTy (S.TPi tmA visA mpA (TCon dn) (arrsTy cbs rB)) ty of
                Nothing -> Nothing
                Just Refl -> case lookupAt sig dn of
                    Nothing -> Nothing
                    Just (Found decl ld) -> case decl of
                        MkDecl ks cs -> case checkNatDecl dn ks cs of
                            Nothing -> Nothing
                            Just (MkIsNatDecl (Is m)) -> case recognizeLogicalKind0 sig g ty ka of
                                Nothing -> Nothing
                                Just kF -> case checkKind sig cr g (TCon dn) KType of
                                    Nothing -> Nothing
                                    Just kx -> case telKindOk sig cr (telLift Zero cbs) (ERet (TCon dn) : g) (CKORet kx cko) of
                                        Nothing -> Nothing
                                        Just ckoB -> case Is (retZeroCtx dn cbs i g) of
                                            Is gz -> case synth sig cr gz z of
                                                Nothing -> Nothing
                                                Just (Synth zTy dz) -> case eqTy zTy (S.shiftTyN (Succ (lamsLen Zero cbs)) rB) of
                                                    Nothing -> Nothing
                                                    Just Refl -> case recognizeLogicalHasTypeWithCtx sig gz z zTy (CKOCoer ckoB) dz of
                                                        Nothing -> Nothing
                                                        Just lz -> case Is (telCtx (telLift Zero cbs) (ERet (TCon dn) : g)) of
                                                            Is gb -> case checkKind sig cr gb (TCon dn) KType of
                                                                Nothing -> Nothing
                                                                Just kp -> case retIhTy (lamsLen Zero cbs) (arrsTy cbs rB) of
                                                                    Is ih -> case checkKind sig cr (ECoer (S.shiftTy Zero i) (S.TPro dn (Succ Zero) [] [TVar Zero]) : ERet (TCon dn) : gb) ih KType of
                                                                        Nothing -> Nothing
                                                                        Just kih -> case Is (retSuccCtx dn cbs i rB g) of
                                                                            Is gs -> case synth sig cr gs s of
                                                                                Nothing -> Nothing
                                                                                Just (Synth sTy ds) -> case eqTy sTy (S.shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) of
                                                                                    Nothing -> Nothing
                                                                                    Just Refl -> case recognizeLogicalHasTypeWithCtx sig gs s sTy (CKOTerm kih (CKOCoer (CKORet kp ckoB))) ds of
                                                                                        Nothing -> Nothing
                                                                                        Just ls -> Just (LTyFixNatR (Is dn) (Is m) (Is a) (Is tm) (Is vis) (Is mp) (Is cbs) (Is rB) (Is q) (Is i) (Is co) (Is r) (Is z) (Is tm2) (Is vis2) (Is mp2) (Is a2) (Is s) (Is tmA) (Is visA) (Is mpA) ld d kF lz ls)
                        MkNewDecl _ _ -> Nothing
                        MkCoDecl _ _ -> Nothing
                        MkFamilyDecl _ _ _ -> Nothing

-- | 'CtxKindOk' of a context, from the kernel kind checker.
ctxKindOk :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> Maybe (CtxKindOk sig g)
ctxKindOk _ _ [] = Just CKONil
ctxKindOk sig cr (en : g) = case ctxKindOk sig cr g of
    Nothing -> Nothing
    Just cko -> case en of
        ETerm a -> case a of
            TPrim _ -> Just (CKOTermPrim cko)
            _ -> case checkKind sig cr g a KType of
                Nothing -> Nothing
                Just ka -> Just (CKOTerm ka cko)
        ERet a -> case checkKind sig cr g a KType of
            Nothing -> Nothing
            Just ka -> Just (CKORet ka cko)
        ETypeR a -> case checkKind sig cr g a KType of
            Nothing -> Nothing
            Just ka -> Just (CKOTypeR ka cko)
        EType _ -> Just (CKOType cko)
        ECoer _ _ -> Just (CKOCoer cko)
        ECoerR _ _ -> Just (CKOCoerR cko)
        ESizeOrd _ -> Nothing
        ESizeSub _ _ -> Nothing

-- | 'CtxKindOk' after the binders of a telescope.
telKindOk :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (bs :: List LamB) (g :: List Entry) -> CtxKindOk sig g -> Maybe (CtxKindOk sig (telCtx bs g))
telKindOk _ _ [] _ cko = Just cko
telKindOk sig cr (MkLamB _ _ a : bs) g cko = case checkKind sig cr g a KType of
    Nothing -> Nothing
    Just ka -> telKindOk sig cr bs (ETerm a : g) (CKOTerm ka cko)

--------------------------------------------------------------------------------
-- Signature classifier (checkSysTSig)
--------------------------------------------------------------------------------

data SuffixLookup d sig remSig where
    MkSuffixLookup ::
        (forall decl. foreach (i :: Nat) -> Lookup remSig i decl -> Lookup sig (plus d i) decl) ->
        SuffixLookup d sig remSig

stepSuffix :: foreach (d :: Nat) -> SuffixLookup d sig (decl0 : rest) -> SuffixLookup (Succ d) sig rest
stepSuffix d (MkSuffixLookup f) =
    MkSuffixLookup (\i l -> case plusSuccRight d i of Refl -> f (Succ i) (LThere l))

hereSuffix :: foreach (d :: Nat) -> SuffixLookup d sig (decl : rest) -> Lookup sig d decl
hereSuffix d (MkSuffixLookup f) = case plusZeroRight d of Refl -> f Zero LHere

data CheckedWrapSlots sig rt tbl d slots where
    MkCheckedWrapSlots ::
        foreach (inner :: SysTTyDesc) ->
        WrapSlotsOk sig rt tbl d slots inner ->
        CheckedWrapSlots sig rt tbl d slots

checkWrapSlots ::
    foreach (sig :: Sig) (rt :: RoleTable) (tbl :: SysTSigTable) (d :: Nat) (ctx :: List Entry) (slots :: List Slot) ->
    RolesSig sig rt ->
    NoTypeVarCtx ctx ->
    WfSlots sig ctx slots ->
    Maybe (CheckedWrapSlots sig rt tbl d slots)
checkWrapSlots sig rt tbl d ctx (SField _ f : post) rsig ntv (WfSlotsField _ _ kf _ _) =
    case checkDeclBoundTy d f of
        Nothing -> Nothing
        Just dbt -> case checkDeclBoundSkel d (skel0 sig rt f) of
            Nothing -> Nothing
            Just dbs -> case checkAllErasedSlots post of
                Nothing -> Nothing
                Just aet -> case recognizeLogicalKind0 sig ctx f kf of
                    Nothing -> Nothing
                    Just lk ->
                        let vu = logicalKindToValidU sig rt rsig f ntv lk
                         in case reveal (skelToDesc tbl (skel0 sig rt f)) of
                                Reveal Nothing _ -> Nothing
                                Reveal (Just inner) eqDesc ->
                                    Just (MkCheckedWrapSlots inner (WSOField dbt dbs vu eqDesc aet))
checkWrapSlots sig rt tbl d ctx (SEx (KTy a) : rest) rsig ntv (WfSlotsEx _ _ restWf) =
    case checkWrapSlots sig rt tbl d (EType (KTy a) : ctx) rest rsig (NTVTypeIdx ntv) restWf of
        Nothing -> Nothing
        Just (MkCheckedWrapSlots inner wso) -> Just (MkCheckedWrapSlots inner (WSOExIdx wso))
checkWrapSlots sig rt tbl d ctx (SEq (MkEqn l r) : rest) rsig ntv (WfSlotsEq _ _ _ _ restWf) =
    case checkWrapSlots sig rt tbl d (ECoer l r : ctx) rest rsig (NTVCoer ntv) restWf of
        Nothing -> Nothing
        Just (MkCheckedWrapSlots inner wso) -> Just (MkCheckedWrapSlots inner (WSOEq wso))
checkWrapSlots sig rt tbl d ctx (SEqR _ : rest) rsig ntv (WfSlotsEqR _ _ _ _ restWf) =
    case checkWrapSlots sig rt tbl d ctx rest rsig ntv restWf of
        Nothing -> Nothing
        Just (MkCheckedWrapSlots inner wso) -> Just (MkCheckedWrapSlots inner (WSOEqR wso))
checkWrapSlots _ _ _ _ _ _ _ _ _ = Nothing

data ClassifiedDecl sig rt pref d decl where
    CD_Skip :: ClassifiedDecl sig rt pref d decl
    CD_Keep ::
        foreach (shape :: SysTDeclDesc) ->
        DeclShapeOk sig rt pref d decl shape ->
        ClassifiedDecl sig rt pref d decl

data IsNatDecl d ks cs where
    MkIsNatDecl :: Is mp -> IsNatDecl d [] [MkCon [], MkCon [SField mp (TCon d)]]

checkNatDecl :: foreach (d :: Nat) (ks :: List Kind) (cs :: List Con) -> Maybe (IsNatDecl d ks cs)
checkNatDecl d ks cs = case ks of
    [] -> case cs of
        c0 : rest1 -> case c0 of
            MkCon s0 -> case s0 of
                [] -> case rest1 of
                    c1 : rest2 -> case rest2 of
                        [] -> case c1 of
                            MkCon s1 -> case s1 of
                                sl : sRest -> case sRest of
                                    [] -> case sl of
                                        SField mp f -> case eqTy f (TCon d) of
                                            Just Refl -> Just (MkIsNatDecl (Is mp))
                                            Nothing -> Nothing
                                        SEx _ -> Nothing
                                        SEq _ -> Nothing
                                        SEqR _ -> Nothing
                                        SPrimField _ -> Nothing
                                        SSizeOrd _ _ _ _ -> Nothing
                                    _ : _ -> Nothing
                                [] -> Nothing
                        _ : _ -> Nothing
                    [] -> Nothing
                _ : _ -> Nothing
        [] -> Nothing
    _ : _ -> Nothing

classifyDecl ::
    foreach (sig :: Sig) (rt :: RoleTable) (pref :: SysTSigTable) (d :: Nat) (decl :: Decl) ->
    RolesSig sig rt ->
    WfCons sig (declParams decl) cs ->
    decl :~: MkDecl ks cs ->
    ClassifiedDecl sig rt pref d decl
classifyDecl sig rt pref d (MkDecl ks cs) rsig wc Refl =
    case checkNatDecl d ks cs of
        Just (MkIsNatDecl _) -> CD_Keep SDNat DSOkNat
        Nothing -> case checkAllIndexKinds ks of
            Nothing -> CD_Skip
            Just aik -> case checkEnumCons cs of
                Just (MkCheckedEnumCons k ords ec) -> CD_Keep (SDEnum k ords) (DSOkEnum aik ec)
                Nothing -> case cs of
                    c0 : rest -> case rest of
                        [] -> case c0 of
                            MkCon slots -> case wc of
                                WfConsCons (WfCon wfSlots) WfConsNil ->
                                    case checkWrapSlots sig rt pref d (paramCtx ks) slots rsig (allIndexKindsNoTypeVar ks aik) wfSlots of
                                        Just (MkCheckedWrapSlots inner wso) -> CD_Keep (SDWrap (slotOrder slots) inner) (DSOkWrap aik wso)
                                        Nothing -> CD_Skip
                        _ : _ -> CD_Skip
                    [] -> CD_Skip

data BuiltSigSuffix d sig rt pref remSig where
    MkBuiltSigSuffix ::
        foreach (suf :: SysTSigTable) ->
        SysTSigOkFrom d sig rt (appendTbl pref suf) remSig suf ->
        BuiltSigSuffix d sig rt pref remSig

buildSysTSigFrom ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (pref :: SysTSigTable) (remSig :: Sig) ->
    RolesSig sig rt ->
    lenTbl pref :~: d ->
    SuffixLookup d sig remSig ->
    WfDecls sig remSig ->
    BuiltSigSuffix d sig rt pref remSig
buildSysTSigFrom _ _ _ _ [] _ _ _ WfDeclsNil = MkBuiltSigSuffix [] STSOkNil
buildSysTSigFrom sig rt d pref (MkDecl ks cs : rest) rsig eqLen sl (WfDeclsCons _ wc wdRest) =
    case classifyDecl sig rt pref d (MkDecl ks cs) rsig wc Refl of
        CD_Skip ->
            case lenAppendSnoc pref Nothing of
                Refl -> case eqLen of
                    Refl -> case buildSysTSigFrom sig rt (Succ d) (appendTbl pref [Nothing]) rest rsig Refl (stepSuffix d sl) wdRest of
                        MkBuiltSigSuffix sufRest okRest ->
                            case appendSnocAssoc pref Nothing sufRest of
                                Refl -> MkBuiltSigSuffix (Nothing : sufRest) (STSOkSkip okRest)
        CD_Keep shape dso ->
            case lenAppendSnoc pref (Just shape) of
                Refl -> case eqLen of
                    Refl -> case buildSysTSigFrom sig rt (Succ d) (appendTbl pref [Just shape]) rest rsig Refl (stepSuffix d sl) wdRest of
                        MkBuiltSigSuffix sufRest okRest ->
                            case appendSnocAssoc pref (Just shape) sufRest of
                                Refl ->
                                    let dsoFull = weakenDeclShapeOk sig rt pref (Just shape : sufRest) d (MkDecl ks cs) shape (leRefl d) dso
                                     in MkBuiltSigSuffix (Just shape : sufRest) (STSOkKeep (hereSuffix d sl) dsoFull okRest)
buildSysTSigFrom sig rt d pref (MkCoDecl _ _ : rest) rsig eqLen sl (WfDeclsCoCons _ _ wdRest) =
    case lenAppendSnoc pref Nothing of
        Refl -> case eqLen of
            Refl -> case buildSysTSigFrom sig rt (Succ d) (appendTbl pref [Nothing]) rest rsig Refl (stepSuffix d sl) wdRest of
                MkBuiltSigSuffix sufRest okRest ->
                    case appendSnocAssoc pref Nothing sufRest of
                        Refl -> MkBuiltSigSuffix (Nothing : sufRest) (STSOkSkip okRest)
buildSysTSigFrom sig rt d pref (MkNewDecl _ _ : rest) rsig eqLen sl (WfDeclsNew _ wdRest) =
    case lenAppendSnoc pref Nothing of
        Refl -> case eqLen of
            Refl -> case buildSysTSigFrom sig rt (Succ d) (appendTbl pref [Nothing]) rest rsig Refl (stepSuffix d sl) wdRest of
                MkBuiltSigSuffix sufRest okRest ->
                    case appendSnocAssoc pref Nothing sufRest of
                        Refl -> MkBuiltSigSuffix (Nothing : sufRest) (STSOkSkip okRest)
buildSysTSigFrom sig rt d pref (MkFamilyDecl _ _ _ : rest) rsig eqLen sl (WfDeclsFamily _ _ _ wdRest) =
    case lenAppendSnoc pref Nothing of
        Refl -> case eqLen of
            Refl -> case buildSysTSigFrom sig rt (Succ d) (appendTbl pref [Nothing]) rest rsig Refl (stepSuffix d sl) wdRest of
                MkBuiltSigSuffix sufRest okRest ->
                    case appendSnocAssoc pref Nothing sufRest of
                        Refl -> MkBuiltSigSuffix (Nothing : sufRest) (STSOkSkip okRest)

-- | Totally classify every declaration of a 'LogicalWfSig' into a certified System T signature table.
checkSysTSig :: foreach (sig :: Sig) -> LogicalWfSig sig -> RecognizedSysTSig sig
checkSysTSig sig (MkLogicalWfSig rt ws ls lr@(MkLeastRoles rsig _)) =
    case buildSysTSigFrom sig rt Zero [] sig rsig Refl (MkSuffixLookup (\_ l -> l)) ws of
        MkBuiltSigSuffix tbl ok -> MkRecognizedSysTSig rt tbl ws ls lr ok

--------------------------------------------------------------------------------
-- Fragment recognizers (Layer 1 & Layer 2)
--------------------------------------------------------------------------------

data FoundNormalMode modes x where
    MkFoundNormalMode ::
        foreach (desc :: SysTTyDesc) ->
        Lookup modes x (VMNormal desc) ->
        FoundNormalMode modes x

lookupNormalMode :: foreach (modes :: List VarMode) (x :: Nat) -> Maybe (FoundNormalMode modes x)
lookupNormalMode (VMNormal d : _) Zero = Just (MkFoundNormalMode d LHere)
lookupNormalMode (_ : _) Zero = Nothing
lookupNormalMode (_ : rest) (Succ x) = case lookupNormalMode rest x of
    Nothing -> Nothing
    Just (MkFoundNormalMode d l) -> Just (MkFoundNormalMode d (LThere l))
lookupNormalMode [] _ = Nothing

data FoundRecPair modes mIdx where
    MkFoundRecPair ::
        foreach (descRes :: SysTTyDesc) ->
        LookupRecPair modes mIdx descRes ->
        FoundRecPair modes mIdx

data IsVMNat m where
    MkIsVMNat :: foreach (d :: Nat) -> IsVMNat (VMNormal (TDNat d))

checkVMNat :: foreach (m :: VarMode) -> Maybe (IsVMNat m)
checkVMNat (VMNormal desc) = case desc of
    TDNat d -> Just (MkIsVMNat d)
    TDEnum _ _ _ -> Nothing
    TDMatch -> Nothing
    TDWrap _ _ _ -> Nothing
    TDArr _ _ -> Nothing
    TDBox _ -> Nothing
    TDCoArr _ -> Nothing
    TDCoArrR _ -> Nothing
checkVMNat VMIrrel = Nothing
checkVMNat VMForbidden = Nothing
checkVMNat (VMRecResult _) = Nothing

data IsVMRecResult m where
    MkIsVMRecResult :: foreach (descRes :: SysTTyDesc) -> IsVMRecResult (VMRecResult descRes)

checkVMRecResult :: foreach (m :: VarMode) -> Maybe (IsVMRecResult m)
checkVMRecResult (VMRecResult descRes) = Just (MkIsVMRecResult descRes)
checkVMRecResult (VMNormal _) = Nothing
checkVMRecResult VMIrrel = Nothing
checkVMRecResult VMForbidden = Nothing

lookupRecPairMode :: foreach (modes :: List VarMode) (mIdx :: Nat) -> Maybe (FoundRecPair modes mIdx)
lookupRecPairMode modes mIdx = case mIdx of
    Zero -> case modes of
        m0 : rest0 -> case checkVMNat m0 of
            Nothing -> Nothing
            Just (MkIsVMNat d0) -> case rest0 of
                m1 : rest1 -> case checkVMNat m1 of
                    Nothing -> Nothing
                    Just (MkIsVMNat d1) -> case decEqNat d0 d1 of
                        No _ -> Nothing
                        Yes Refl -> case rest1 of
                            m2 : _ -> case checkVMRecResult m2 of
                                Just (MkIsVMRecResult descRes) -> Just (MkFoundRecPair descRes LRPHere)
                                Nothing -> Nothing
                            [] -> Nothing
                [] -> Nothing
        [] -> Nothing
    Succ m -> case modes of
        _ : rest -> case lookupRecPairMode rest m of
            Nothing -> Nothing
            Just (MkFoundRecPair d lrp) -> Just (MkFoundRecPair d (LRPThere lrp))
        [] -> Nothing

checkErasedAltDesc ::
    foreach (ord :: List SlotTag) (descR :: SysTTyDesc) (altDesc :: SysTTyDesc) ->
    Maybe (ErasedAltDescOk ord descR altDesc)
checkErasedAltDesc [] descR altDesc = case decEqSysTTyDesc descR altDesc of
    Just Refl -> Just EADNil
    Nothing -> Nothing
checkErasedAltDesc (TagTy : ord) descR (TDBox inner) =
    case checkErasedAltDesc ord descR inner of
        Just r -> Just (EADBox ITB_Ty r)
        Nothing -> Nothing
checkErasedAltDesc (TagTyK : ord) descR (TDBox inner) =
    case checkErasedAltDesc ord descR inner of
        Just r -> Just (EADBox ITB_TyK r)
        Nothing -> Nothing
checkErasedAltDesc (TagTyArr : ord) descR (TDBox inner) =
    case checkErasedAltDesc ord descR inner of
        Just r -> Just (EADBox ITB_TyArr r)
        Nothing -> Nothing
checkErasedAltDesc (TagCo : ord) descR (TDCoArr inner) =
    case checkErasedAltDesc ord descR inner of
        Just r -> Just (EADCo r)
        Nothing -> Nothing
checkErasedAltDesc (TagCo : ord) descR (TDCoArrR inner) =
    case checkErasedAltDesc ord descR inner of
        Just r -> Just (EADCoR r)
        Nothing -> Nothing
checkErasedAltDesc _ _ _ = Nothing

checkWrapAltDesc ::
    foreach (ord :: List SlotTag) (inner :: SysTTyDesc) (descR :: SysTTyDesc) (altDesc :: SysTTyDesc) ->
    Maybe (WrapAltDescOk ord inner descR altDesc)
checkWrapAltDesc (TagTm : post) inner descR (TDArr inner' after) =
    case decEqSysTTyDesc inner inner' of
        Nothing -> Nothing
        Just Refl -> case checkErasedAltDesc post descR after of
            Nothing -> Nothing
            Just ead -> Just (WADField ead)
checkWrapAltDesc (TagTy : rest) inner descR (TDBox body) =
    case checkWrapAltDesc rest inner descR body of
        Just w -> Just (WADBox ITB_Ty w)
        Nothing -> Nothing
checkWrapAltDesc (TagTyK : rest) inner descR (TDBox body) =
    case checkWrapAltDesc rest inner descR body of
        Just w -> Just (WADBox ITB_TyK w)
        Nothing -> Nothing
checkWrapAltDesc (TagTyArr : rest) inner descR (TDBox body) =
    case checkWrapAltDesc rest inner descR body of
        Just w -> Just (WADBox ITB_TyArr w)
        Nothing -> Nothing
checkWrapAltDesc (TagCo : rest) inner descR (TDCoArr body) =
    case checkWrapAltDesc rest inner descR body of
        Just w -> Just (WADCo w)
        Nothing -> Nothing
checkWrapAltDesc (TagCo : rest) inner descR (TDCoArrR body) =
    case checkWrapAltDesc rest inner descR body of
        Just w -> Just (WADCoR w)
        Nothing -> Nothing
checkWrapAltDesc _ _ _ _ = Nothing

checkAllErasedTags :: foreach (ord :: List SlotTag) -> Maybe (AllErasedTags ord)
checkAllErasedTags [] = Just AETNil
checkAllErasedTags (TagTy : rest) = case checkAllErasedTags rest of
    Just r -> Just (AETCons EraseTy r)
    Nothing -> Nothing
checkAllErasedTags (TagTyK : rest) = case checkAllErasedTags rest of
    Just r -> Just (AETCons EraseTyK r)
    Nothing -> Nothing
checkAllErasedTags (TagTyArr : rest) = case checkAllErasedTags rest of
    Just r -> Just (AETCons EraseTyArr r)
    Nothing -> Nothing
checkAllErasedTags (TagCo : rest) = case checkAllErasedTags rest of
    Just r -> Just (AETCons EraseCo r)
    Nothing -> Nothing
checkAllErasedTags _ = Nothing

checkOneFieldTags :: foreach (ord :: List SlotTag) -> Maybe (OneFieldTags ord)
checkOneFieldTags (TagTm : post) = case checkAllErasedTags post of
    Just aet -> Just (OFTField aet)
    Nothing -> Nothing
checkOneFieldTags (TagTy : rest) = case checkOneFieldTags rest of
    Just r -> Just (OFTErased EraseTy r)
    Nothing -> Nothing
checkOneFieldTags (TagTyK : rest) = case checkOneFieldTags rest of
    Just r -> Just (OFTErased EraseTyK r)
    Nothing -> Nothing
checkOneFieldTags (TagTyArr : rest) = case checkOneFieldTags rest of
    Just r -> Just (OFTErased EraseTyArr r)
    Nothing -> Nothing
checkOneFieldTags (TagCo : rest) = case checkOneFieldTags rest of
    Just r -> Just (OFTErased EraseCo r)
    Nothing -> Nothing
checkOneFieldTags _ = Nothing

data RecognizedWrapField allowFix sig rt tbl modes g e1 where
    MkRecognizedWrapField ::
        foreach (fTy :: Ty) (inner :: SysTTyDesc) ->
        SystemTFragmentCore allowFix sig rt tbl modes g e1 fTy inner ->
        RecognizedWrapField allowFix sig rt tbl modes g e1

recognizeWrapField ::
    foreach (allowFix :: Bool) (sig :: Sig) (rt :: RoleTable) (tbl :: SysTSigTable) (modes :: List VarMode) (g :: List Entry) (e1 :: Expr) ->
    SysTSigOk sig rt tbl ->
    SlotsOk sig g slots xs kos [e1] env ->
    Maybe (RecognizedWrapField allowFix sig rt tbl modes g e1)
recognizeWrapField af sig rt tbl modes g e1 ok (SlotsField de rest) = case allRestEmpty rest of
    Nothing -> Nothing
    Just Refl -> case typeOfD sig g e1 de of
        Is fTy -> case recognizeCore af sig rt tbl ok modes g e1 fTy de of
            Nothing -> Nothing
            Just (MkRecognizedCore inner _ core1) -> Just (MkRecognizedWrapField fTy inner core1)
recognizeWrapField af sig rt tbl modes g e1 ok (SlotsEx _ rest) = recognizeWrapField af sig rt tbl modes g e1 ok rest
recognizeWrapField af sig rt tbl modes g e1 ok (SlotsEq _ rest) = recognizeWrapField af sig rt tbl modes g e1 ok rest
recognizeWrapField af sig rt tbl modes g e1 ok (SlotsEqR _ rest) = recognizeWrapField af sig rt tbl modes g e1 ok rest
recognizeWrapField _ _ _ _ _ _ _ _ _ = Nothing

allRestEmpty :: SlotsOk sig g slots xs kos es env -> Maybe (es :~: [])
allRestEmpty SlotsNil = Just Refl
allRestEmpty (SlotsEx _ rest) = allRestEmpty rest
allRestEmpty (SlotsEq _ rest) = allRestEmpty rest
allRestEmpty (SlotsEqR _ rest) = allRestEmpty rest
allRestEmpty (SlotsSizeOrd _ rest) = allRestEmpty rest
allRestEmpty (SlotsPrim _ _) = Nothing
allRestEmpty (SlotsField _ _) = Nothing

data RecognizedCore allowFix sig rt tbl modes g e ty where
    MkRecognizedCore ::
        foreach (desc :: SysTTyDesc) ->
        descToSkel desc :~: skel0 sig rt ty ->
        SystemTFragmentCore allowFix sig rt tbl modes g e ty desc ->
        RecognizedCore allowFix sig rt tbl modes g e ty

recognizeEnumAlts ::
    foreach (allowFix :: Bool) (sig :: Sig) (rt :: RoleTable) (tbl :: SysTSigTable) (modes :: List VarMode) (g :: List Entry) (alts :: List Expr) (ords :: List (List SlotTag)) (descR :: SysTTyDesc) ->
    SysTSigOk sig rt tbl ->
    AltsOk sig g q alts cs ts r ->
    Maybe (EnumAltsFrag allowFix sig rt tbl modes g alts ords descR)
recognizeEnumAlts _ _ _ _ _ _ [] [] _ _ AltsNil = Just EAFNil
recognizeEnumAlts af sig rt tbl modes g (alt : alts) (ord : ords) descR ok (AltsCons _ dAlt rest) =
    case checkAllErasedTags ord of
        Nothing -> Nothing
        Just aet -> case typeOfD sig g alt dAlt of
            Is altTyW -> case recognizeCore af sig rt tbl ok modes g alt altTyW dAlt of
                Nothing -> Nothing
                Just (MkRecognizedCore altDesc _ coreAlt) ->
                    case checkErasedAltDesc ord descR altDesc of
                        Nothing -> Nothing
                        Just ead -> case recognizeEnumAlts af sig rt tbl modes g alts ords descR ok rest of
                            Nothing -> Nothing
                            Just restFrag -> Just (EAFCons (Is ord) aet ead coreAlt restFrag)
recognizeEnumAlts _ _ _ _ _ _ _ _ _ _ _ = Nothing

recognizeEnumRAlts ::
    foreach (allowFix :: Bool) (sig :: Sig) (rt :: RoleTable) (tbl :: SysTSigTable) (modes :: List VarMode) (g :: List Entry) (alts :: List Expr) (ords :: List (List SlotTag)) (descR :: SysTTyDesc) ->
    SysTSigOk sig rt tbl ->
    AltsROk sig g q alts cs ts i d j r ->
    Maybe (EnumRAltsFrag allowFix sig rt tbl modes g alts ords descR)
recognizeEnumRAlts _ _ _ _ _ _ [] [] _ _ AltsRNil = Just ERAFNil
recognizeEnumRAlts af sig rt tbl modes g (alt : alts) ([] : ords) descR ok (AltsRCons _ _ dAlt rest) =
    case typeOfD sig g alt dAlt of
        Is altTyW -> case recognizeCore af sig rt tbl ok modes g alt altTyW dAlt of
            Nothing -> Nothing
            Just (MkRecognizedCore (TDCoArr descR') _ coreAlt) ->
                case decEqSysTTyDesc descR descR' of
                    Nothing -> Nothing
                    Just Refl -> case recognizeEnumRAlts af sig rt tbl modes g alts ords descR ok rest of
                        Nothing -> Nothing
                        Just restFrag -> Just (ERAFCons coreAlt restFrag)
            Just _ -> Nothing
recognizeEnumRAlts _ _ _ _ _ _ _ _ _ _ _ = Nothing

data IsNatZConArgs ts ord xs kos es where
    MkIsNatZConArgs :: IsNatZConArgs [] [] [] [] []

checkNatZConArgs ::
    foreach (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    Maybe (IsNatZConArgs ts ord xs kos es)
checkNatZConArgs [] [] [] [] [] = Just MkIsNatZConArgs
checkNatZConArgs _ _ _ _ _ = Nothing

data IsNatSConArgs ts ord xs kos es where
    MkIsNatSConArgs :: foreach (e1 :: Expr) -> IsNatSConArgs [] [TagTm] [] [] [e1]

checkNatSConArgs ::
    foreach (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    Maybe (IsNatSConArgs ts ord xs kos es)
checkNatSConArgs ts ord xs kos es = case ts of
    [] -> case ord of
        t0 : ordRest -> case ordRest of
            [] -> case t0 of
                TagTm -> case xs of
                    [] -> case kos of
                        [] -> case es of
                            e1 : esRest -> case esRest of
                                [] -> Just (MkIsNatSConArgs e1)
                                _ : _ -> Nothing
                            [] -> Nothing
                        _ : _ -> Nothing
                    _ : _ -> Nothing
                TagTy -> Nothing
                TagTyK -> Nothing
                TagTyArr -> Nothing
                TagCo -> Nothing
                TagPrim -> Nothing
            _ : _ -> Nothing
        [] -> Nothing
    _ : _ -> Nothing

data IsSingleTagTm ord where
    MkIsSingleTagTm :: IsSingleTagTm [TagTm]

checkSingleTagTm :: foreach (ord :: List SlotTag) -> Maybe (IsSingleTagTm ord)
checkSingleTagTm ord = case ord of
    t0 : rest -> case rest of
        [] -> case t0 of
            TagTm -> Just MkIsSingleTagTm
            TagTy -> Nothing
            TagTyK -> Nothing
            TagTyArr -> Nothing
            TagCo -> Nothing
            TagPrim -> Nothing
        _ : _ -> Nothing
    [] -> Nothing

data IsOneAlt alts where
    MkIsOneAlt :: foreach (alt :: Expr) -> IsOneAlt [alt]

checkOneAlt :: foreach (alts :: List Expr) -> Maybe (IsOneAlt alts)
checkOneAlt alts = case alts of
    alt : rest -> case rest of
        [] -> Just (MkIsOneAlt alt)
        _ : _ -> Nothing
    [] -> Nothing

data IsTwoAlts alts where
    MkIsTwoAlts :: foreach (altZ :: Expr) (altS :: Expr) -> IsTwoAlts [altZ, altS]

checkTwoAlts :: foreach (alts :: List Expr) -> Maybe (IsTwoAlts alts)
checkTwoAlts alts = case alts of
    altZ : rest1 -> case rest1 of
        altS : rest2 -> case rest2 of
            [] -> Just (MkIsTwoAlts altZ altS)
            _ : _ -> Nothing
        [] -> Nothing
    [] -> Nothing

data PrimRecShape body where
    PRS_Lam ::
        foreach (tm1 :: TermMode) (mp1 :: Ty) (q :: Ty) (tm2 :: TermMode) (mp2 :: Ty) (d :: Nat) (r :: Ty) (altZ :: Expr) (stepBody :: Expr) ->
        PrimRecShape (ELam tm1 mp1 (TCon d) (ECase q (EVar Zero) r [altZ, ELam tm2 mp2 (TCon d) stepBody]))
    PRS_LamR ::
        foreach (tm1 :: TermMode) (vis :: RetVis) (mp1 :: Ty) (q :: Ty) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (d :: Nat) (r :: Ty) (altZ :: Expr) (stepBody :: Expr) ->
        PrimRecShape (ELamR tm1 vis mp1 (TCon d) (ECase q (EVar Zero) r [altZ, ELamR tm2 vis2 mp2 (TCon d) stepBody]))
    PRS_CaseR ::
        foreach (tm1 :: TermMode) (vis :: RetVis) (mp1 :: Ty) (q :: Ty) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (d :: Nat) (idx :: Ty) (co :: Co) (r :: Ty) (altZ :: Expr) (stepBody :: Expr) ->
        PrimRecShape (ELamR tm1 vis mp1 (TCon d) (ECaseR q idx (EVar Zero) co r [altZ, ELamR tm2 vis2 mp2 (TCon d) stepBody]))

data IsEVarZero e where
    MkIsEVarZero :: IsEVarZero (EVar Zero)

checkEVarZero :: foreach (e :: Expr) -> Maybe (IsEVarZero e)
checkEVarZero (EVar Zero) = Just MkIsEVarZero
checkEVarZero _ = Nothing

data IsTConTy t where
    MkIsTConTy :: foreach (d :: Nat) -> IsTConTy (TCon d)

checkTConTy :: foreach (t :: Ty) -> Maybe (IsTConTy t)
checkTConTy (TCon d) = Just (MkIsTConTy d)
checkTConTy _ = Nothing

data IsELamOf d e where
    MkIsELamOf :: foreach (tm :: TermMode) (mp :: Ty) (stepBody :: Expr) -> IsELamOf d (ELam tm mp (TCon d) stepBody)

checkELamOf :: foreach (d :: Nat) (e :: Expr) -> Maybe (IsELamOf d e)
checkELamOf d (ELam tm mp t stepBody) = case eqTy t (TCon d) of
    Just Refl -> Just (MkIsELamOf tm mp stepBody)
    Nothing -> Nothing
checkELamOf _ _ = Nothing

data IsELamROf d e where
    MkIsELamROf :: foreach (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (stepBody :: Expr) -> IsELamROf d (ELamR tm vis mp (TCon d) stepBody)

checkELamROf :: foreach (d :: Nat) (e :: Expr) -> Maybe (IsELamROf d e)
checkELamROf d (ELamR tm vis mp t stepBody) = case eqTy t (TCon d) of
    Just Refl -> Just (MkIsELamROf tm vis mp stepBody)
    Nothing -> Nothing
checkELamROf _ _ = Nothing

checkPrimRecShape :: foreach (body :: Expr) -> Maybe (PrimRecShape body)
checkPrimRecShape (ELam tm1 mp1 t inner) = case checkTConTy t of
    Nothing -> Nothing
    Just (MkIsTConTy d) -> case inner of
        ECase q scrut r alts -> case checkEVarZero scrut of
            Nothing -> Nothing
            Just MkIsEVarZero -> case checkTwoAlts alts of
                Nothing -> Nothing
                Just (MkIsTwoAlts altZ altS) -> case checkELamOf d altS of
                    Nothing -> Nothing
                    Just (MkIsELamOf tm2 mp2 stepBody) -> Just (PRS_Lam tm1 mp1 q tm2 mp2 d r altZ stepBody)
        _ -> Nothing
checkPrimRecShape (ELamR tm1 vis mp1 t inner) = case checkTConTy t of
    Nothing -> Nothing
    Just (MkIsTConTy d) -> case inner of
        ECase q scrut r alts -> case checkEVarZero scrut of
            Nothing -> Nothing
            Just MkIsEVarZero -> case checkTwoAlts alts of
                Nothing -> Nothing
                Just (MkIsTwoAlts altZ altS) -> case checkELamROf d altS of
                    Nothing -> Nothing
                    Just (MkIsELamROf tm2 vis2 mp2 stepBody) -> Just (PRS_LamR tm1 vis mp1 q tm2 vis2 mp2 d r altZ stepBody)
        ECaseR q idx scrut co r alts -> case checkEVarZero scrut of
            Nothing -> Nothing
            Just MkIsEVarZero -> case checkTwoAlts alts of
                Nothing -> Nothing
                Just (MkIsTwoAlts altZ altS) -> case checkELamROf d altS of
                    Nothing -> Nothing
                    Just (MkIsELamROf tm2 vis2 mp2 stepBody) -> Just (PRS_CaseR tm1 vis mp1 q tm2 vis2 mp2 d idx co r altZ stepBody)
        _ -> Nothing
checkPrimRecShape _ = Nothing

-- | Shared fail-closed structural recognizer for both Layer 1 (@allowFix = False@) and Layer 2 (@allowFix = True@).
recognizeCore ::
    foreach (allowFix :: Bool) (sig :: Sig) (rt :: RoleTable) (tbl :: SysTSigTable) ->
    SysTSigOk sig rt tbl ->
    foreach (modes :: List VarMode) (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    HasType sig g e ty ->
    Maybe (RecognizedCore allowFix sig rt tbl modes g e ty)
recognizeCore af sig rt tbl ok modes g e ty dh = case e of
    EApp f arg -> case af of
        True -> case f of
            EVar fIdx -> case arg of
                EVar mIdx -> case decEqNat fIdx (Succ (Succ mIdx)) of
                    Yes Refl -> case lookupRecPairMode modes mIdx of
                        Just (MkFoundRecPair descRes lrp) ->
                            case decEqSkel (descToSkel descRes) (skel0 sig rt ty) of
                                Just eqSk -> Just (MkRecognizedCore descRes eqSk (STF_RecCall (Is descRes) lrp))
                                Nothing -> Nothing
                        Nothing -> recognizeCoreApp True sig rt tbl ok modes g (EVar fIdx) (EVar mIdx) ty dh
                    No _ -> recognizeCoreApp True sig rt tbl ok modes g (EVar fIdx) (EVar mIdx) ty dh
                _ -> recognizeCoreApp True sig rt tbl ok modes g (EVar fIdx) arg ty dh
            _ -> recognizeCoreApp True sig rt tbl ok modes g f arg ty dh
        False -> recognizeCoreApp False sig rt tbl ok modes g f arg ty dh
    EVar x -> case lookupNormalMode modes x of
        Nothing -> Nothing
        Just (MkFoundNormalMode desc lk) -> case decEqSkel (descToSkel desc) (skel0 sig rt ty) of
            Just eqSk -> Just (MkRecognizedCore desc eqSk (STF_Var (Is desc) lk))
            Nothing -> Nothing
    EMatch _ -> case dh of
        TyMatch -> Just (MkRecognizedCore TDMatch Refl STF_Match)
    ELam _ _ a body -> case dh of
        TyLam _ _ dBody _ -> case reveal (skelToDesc tbl (skel0 sig rt a)) of
            Reveal Nothing _ -> Nothing
            Reveal (Just descA) _ -> case typeOfD sig (ETerm a : g) body dBody of
                Is b -> case recognizeCore af sig rt tbl ok (VMNormal descA : modes) (ETerm a : g) body b dBody of
                    Nothing -> Nothing
                    Just (MkRecognizedCore descB _ coreB) ->
                        case decEqSkel (descToSkel (TDArr descA descB)) (skel0 sig rt ty) of
                            Just eqSk -> Just (MkRecognizedCore (TDArr descA descB) eqSk (STF_Lam (Is descA) (Is descB) coreB))
                            Nothing -> Nothing
    ELamR _ _ _ a body -> case dh of
        TyLamR _ _ _ dBody -> case reveal (skelToDesc tbl (skel0 sig rt a)) of
            Reveal Nothing _ -> Nothing
            Reveal (Just descA) _ -> case typeOfD sig (ERet a : g) body dBody of
                Is b -> case recognizeCore af sig rt tbl ok (VMNormal descA : modes) (ERet a : g) body b dBody of
                    Nothing -> Nothing
                    Just (MkRecognizedCore descB _ coreB) ->
                        case decEqSkel (descToSkel (TDArr descA descB)) (skel0 sig rt ty) of
                            Just eqSk -> Just (MkRecognizedCore (TDArr descA descB) eqSk (STF_LamR (Is descA) (Is descB) coreB))
                            Nothing -> Nothing
    ETLam _ k body -> case k of
        KTy kInner -> case dh of
            TyTLam _ _ dBody -> case typeOfD sig (EType (KTy kInner) : g) body dBody of
                Is b -> case recognizeCore af sig rt tbl ok (VMIrrel : modes) (EType (KTy kInner) : g) body b dBody of
                    Nothing -> Nothing
                    Just (MkRecognizedCore descB _ coreB) ->
                        case decEqSkel (descToSkel (TDBox descB)) (skel0 sig rt ty) of
                            Just eqSk -> Just (MkRecognizedCore (TDBox descB) eqSk (STF_TLamIdx (Is descB) coreB))
                            Nothing -> Nothing
        KType -> Nothing
        KUnboxed _ -> Nothing
        KFun _ _ _ -> Nothing
        KCoFun _ _ _ -> Nothing
    ETApp f _ -> case dh of
        TyTApp df _ -> case typeOfD sig g f df of
            Is fTy -> case fTy of
                TAll _ _ (KTy _) _ -> case recognizeCore af sig rt tbl ok modes g f fTy df of
                    Nothing -> Nothing
                    Just (MkRecognizedCore (TDBox descB) _ coreF) ->
                        case decEqSkel (descToSkel descB) (skel0 sig rt ty) of
                            Just eqSk -> Just (MkRecognizedCore descB eqSk (STF_TAppIdx (Is descB) coreF))
                            Nothing -> Nothing
                    Just _ -> Nothing
                _ -> Nothing
    ECoLam t1 t2 body -> case dh of
        TyCoLam _ _ _ dBody -> case typeOfD sig (ECoer t1 t2 : g) body dBody of
            Is b -> case recognizeCore af sig rt tbl ok (VMIrrel : modes) (ECoer t1 t2 : g) body b dBody of
                Nothing -> Nothing
                Just (MkRecognizedCore descB _ coreB) ->
                    case decEqSkel (descToSkel (TDCoArr descB)) (skel0 sig rt ty) of
                        Just eqSk -> Just (MkRecognizedCore (TDCoArr descB) eqSk (STF_CoLam (Is descB) coreB))
                        Nothing -> Nothing
    ECoLamR t1 t2 body -> case dh of
        TyCoLamR _ _ _ dBody -> case typeOfD sig (ECoerR t1 t2 : g) body dBody of
            Is b -> case recognizeCore af sig rt tbl ok (VMIrrel : modes) (ECoerR t1 t2 : g) body b dBody of
                Nothing -> Nothing
                Just (MkRecognizedCore descB _ coreB) ->
                    case decEqSkel (descToSkel (TDCoArrR descB)) (skel0 sig rt ty) of
                        Just eqSk -> Just (MkRecognizedCore (TDCoArrR descB) eqSk (STF_CoLamR (Is descB) coreB))
                        Nothing -> Nothing
    ECoApp f _ -> case dh of
        TyCoApp df _ -> case typeOfD sig g f df of
            Is fTy -> case recognizeCore af sig rt tbl ok modes g f fTy df of
                Nothing -> Nothing
                Just (MkRecognizedCore (TDCoArr descB) _ coreF) ->
                    case decEqSkel (descToSkel descB) (skel0 sig rt ty) of
                        Just eqSk -> Just (MkRecognizedCore descB eqSk (STF_CoApp (Is descB) coreF))
                        Nothing -> Nothing
                Just _ -> Nothing
    ECoAppR f _ -> case dh of
        TyCoAppR df _ -> case typeOfD sig g f df of
            Is fTy -> case recognizeCore af sig rt tbl ok modes g f fTy df of
                Nothing -> Nothing
                Just (MkRecognizedCore (TDCoArrR descB) _ coreF) ->
                    case decEqSkel (descToSkel descB) (skel0 sig rt ty) of
                        Just eqSk -> Just (MkRecognizedCore descB eqSk (STF_CoAppR (Is descB) coreF))
                        Nothing -> Nothing
                Just _ -> Nothing
    ECast e1 _ -> case dh of
        TyCast de _ _ -> case typeOfD sig g e1 de of
            Is t1 -> case decEqSkel (skel0 sig rt t1) (skel0 sig rt ty) of
                Nothing -> Nothing
                Just eqSk -> case recognizeCore af sig rt tbl ok modes g e1 t1 de of
                    Nothing -> Nothing
                    Just (MkRecognizedCore desc eq1 coreE) ->
                        case eqSk of
                            Refl -> Just (MkRecognizedCore desc eq1 (STF_Cast Refl coreE))
        TyCastSolo _ _ _ -> Nothing
        TyCastPrim _ _ -> Nothing
    ECastR e1 _ -> case dh of
        TyCastR de _ _ -> case typeOfD sig g e1 de of
            Is t1 -> case decEqSkel (skel0 sig rt t1) (skel0 sig rt ty) of
                Nothing -> Nothing
                Just eqSk -> case recognizeCore af sig rt tbl ok modes g e1 t1 de of
                    Nothing -> Nothing
                    Just (MkRecognizedCore desc eq1 coreE) ->
                        case eqSk of
                            Refl -> Just (MkRecognizedCore desc eq1 (STF_CastR Refl coreE))
        TyCastRSolo _ _ _ -> Nothing
        TyCastRPrim _ _ -> Nothing
    ECon d i ts ord xs kos es -> case dh of
        TyCon ld lc _ sok -> case reveal (lookupDeclDesc tbl d) of
            Reveal Nothing _ -> Nothing
            Reveal (Just SDNat) eqTbl ->
                case lookupSysTSigOk sig d ok eqTbl of
                    MkDeclOkAt _ ld' DSOkNat -> case lookupAlgUnique ld (lookupAlgInd ld') of
                        AlgEq Refl Refl -> case i of
                            Zero -> case checkNatZConArgs ts ord xs kos es of
                                Just MkIsNatZConArgs ->
                                    case decEqSkel (SKCon d []) (skel0 sig rt ty) of
                                        Just eqSk -> Just (MkRecognizedCore (TDNat d) eqSk (STF_ConNatZ (Is d) eqTbl))
                                        Nothing -> Nothing
                                Nothing -> Nothing
                            Succ i' -> case i' of
                                Zero -> case checkNatSConArgs ts ord xs kos es of
                                    Just (MkIsNatSConArgs e1) -> case lc of
                                        LThere LHere -> case sok of
                                            SlotsField de1 SlotsNil ->
                                                case recognizeCore af sig rt tbl ok modes g e1 (TCon d) de1 of
                                                    Nothing -> Nothing
                                                    Just (MkRecognizedCore (TDNat d') _ core1) ->
                                                        case decEqNat d d' of
                                                            Yes Refl -> case decEqSkel (SKCon d []) (skel0 sig rt ty) of
                                                                Just eqSk -> Just (MkRecognizedCore (TDNat d) eqSk (STF_ConNatS (Is d) eqTbl core1))
                                                                Nothing -> Nothing
                                                            No _ -> Nothing
                                                    Just _ -> Nothing
                                    Nothing -> Nothing
                                Succ _ -> Nothing
            Reveal (Just (SDEnum k ords)) eqTbl ->
                case lookupSysTSigOk sig d ok eqTbl of
                    MkDeclOkAt _ ld' (DSOkEnum _ ec) -> case lookupAlgUnique ld (lookupAlgInd ld') of
                        AlgEq Refl Refl -> case es of
                            [] -> case lookupEnumCon ec lc of
                                MkEnumConInfo lt lk aes ->
                                    case decEqSkel (SKCon d []) (skel0 sig rt ty) of
                                        Just eqSk ->
                                            Just
                                                ( MkRecognizedCore
                                                    (TDEnum d k ords)
                                                    eqSk
                                                    (STF_ConEnum (Is d) (Is k) (Is ords) (Is i) (Is ord) eqTbl lt lk (erasedSlotsTags aes))
                                                )
                                        Nothing -> Nothing
                            _ : _ -> Nothing
            Reveal (Just (SDWrap ord' inner)) eqTbl ->
                case lookupSysTSigOk sig d ok eqTbl of
                    MkDeclOkAt _ ld' (DSOkWrap _ wso) -> case lookupAlgUnique ld (lookupAlgInd ld') of
                        AlgEq Refl Refl -> case i of
                            Zero -> case checkOneAlt es of
                                Just (MkIsOneAlt e1) -> case lc of
                                    LHere -> case recognizeWrapField af sig rt tbl modes g e1 ok sok of
                                        Nothing -> Nothing
                                        Just (MkRecognizedWrapField _ inner' core1) ->
                                            case decEqSysTTyDesc inner inner' of
                                                Nothing -> Nothing
                                                Just Refl -> case decEqSkel (SKCon d []) (skel0 sig rt ty) of
                                                    Just eqSk ->
                                                        Just
                                                            ( MkRecognizedCore
                                                                (TDWrap d ord' inner)
                                                                eqSk
                                                                (STF_ConWrap (Is d) (Is ord') (Is inner) eqTbl (wrapSlotsOneFieldTags wso) core1)
                                                            )
                                                    Nothing -> Nothing
                                Nothing -> Nothing
                            Succ _ -> Nothing
    ECaseMatch e1 r m u -> case dh of
        TyCaseMatch de _ dm du -> case recognizeCore af sig rt tbl ok modes g e1 TMatchability de of
            Nothing -> Nothing
            Just (MkRecognizedCore TDMatch _ coreE) ->
                case recognizeCore af sig rt tbl ok modes g m r dm of
                    Nothing -> Nothing
                    Just (MkRecognizedCore descR eqR coreM) ->
                        case recognizeCore af sig rt tbl ok modes g u r du of
                            Nothing -> Nothing
                            Just (MkRecognizedCore descR' _ coreU) ->
                                case decEqSysTTyDesc descR descR' of
                                    Just Refl -> Just (MkRecognizedCore descR eqR (STF_CaseMatch (Is descR) coreE coreM coreU))
                                    Nothing -> Nothing
            Just _ -> Nothing
    ECase _ e1 r alts -> case dh of
        TyCase _ de _ _ _ aok -> case typeOfD sig g e1 de of
            Is eTy -> case recognizeCore af sig rt tbl ok modes g e1 eTy de of
                Nothing -> Nothing
                Just (MkRecognizedCore descE _ coreE) -> case descE of
                    TDNat d -> case checkTwoAlts alts of
                        Just (MkIsTwoAlts altZ altS) -> case aok of
                            AltsCons _ dZ (AltsCons _ dS AltsNil) ->
                                case typeOfD sig g altZ dZ of
                                    Is zTy -> case typeOfD sig g altS dS of
                                        Is sTy -> case recognizeCore af sig rt tbl ok modes g altZ zTy dZ of
                                            Nothing -> Nothing
                                            Just (MkRecognizedCore descR _ coreZ) ->
                                                case recognizeCore af sig rt tbl ok modes g altS sTy dS of
                                                    Nothing -> Nothing
                                                    Just (MkRecognizedCore (TDArr (TDNat d') descR') _ coreS) ->
                                                        case decEqNat d d' of
                                                            No _ -> Nothing
                                                            Yes Refl -> case decEqSysTTyDesc descR descR' of
                                                                Nothing -> Nothing
                                                                Just Refl -> case decEqSkel (descToSkel descR) (skel0 sig rt r) of
                                                                    Just eqR -> Just (MkRecognizedCore descR eqR (STF_CaseNat (Is d) (Is descR) coreE coreZ coreS))
                                                                    Nothing -> Nothing
                                                    Just _ -> Nothing
                        Nothing -> Nothing
                    TDEnum d k ords ->
                        case reveal (skelToDesc tbl (skel0 sig rt r)) of
                            Reveal Nothing _ -> Nothing
                            Reveal (Just descR) eqDesc ->
                                case recognizeEnumAlts af sig rt tbl modes g alts ords descR ok aok of
                                    Nothing -> Nothing
                                    Just eAlts ->
                                        Just (MkRecognizedCore descR (skelToDescSound tbl (skel0 sig rt r) descR eqDesc) (STF_CaseEnum (Is d) (Is k) (Is ords) (Is descR) coreE eAlts))
                    TDWrap d ord inner -> case checkOneAlt alts of
                        Just (MkIsOneAlt alt) -> case aok of
                            AltsCons _ dAlt AltsNil ->
                                case checkOneFieldTags ord of
                                    Nothing -> Nothing
                                    Just oft -> case reveal (skelToDesc tbl (skel0 sig rt r)) of
                                        Reveal Nothing _ -> Nothing
                                        Reveal (Just descR) eqDesc -> case typeOfD sig g alt dAlt of
                                            Is altTyW -> case recognizeCore af sig rt tbl ok modes g alt altTyW dAlt of
                                                Nothing -> Nothing
                                                Just (MkRecognizedCore altDesc _ coreAlt) ->
                                                    case checkWrapAltDesc ord inner descR altDesc of
                                                        Nothing -> Nothing
                                                        Just wad ->
                                                            Just
                                                                ( MkRecognizedCore
                                                                    descR
                                                                    (skelToDescSound tbl (skel0 sig rt r) descR eqDesc)
                                                                    (STF_CaseWrap (Is d) (Is ord) (Is inner) (Is descR) coreE oft wad coreAlt)
                                                                )
                        Nothing -> Nothing
                    TDMatch -> Nothing
                    TDArr _ _ -> Nothing
                    TDBox _ -> Nothing
                    TDCoArr _ -> Nothing
                    TDCoArrR _ -> Nothing
    ECaseR _ _ e1 _ r alts -> case dh of
        TyCaseR _ de _ _ _ _ _ aok -> case typeOfD sig g e1 de of
            Is eTy -> case recognizeCore af sig rt tbl ok modes g e1 eTy de of
                Nothing -> Nothing
                Just (MkRecognizedCore descE _ coreE) -> case descE of
                    TDNat d -> case checkTwoAlts alts of
                        Just (MkIsTwoAlts altZ altS) -> case aok of
                            AltsRCons _ _ dZ (AltsRCons _ _ dS AltsRNil) ->
                                case typeOfD sig g altZ dZ of
                                    Is zTy -> case typeOfD sig g altS dS of
                                        Is sTy -> case recognizeCore af sig rt tbl ok modes g altZ zTy dZ of
                                            Nothing -> Nothing
                                            Just (MkRecognizedCore (TDCoArr descR) _ coreZ) ->
                                                case recognizeCore af sig rt tbl ok modes g altS sTy dS of
                                                    Nothing -> Nothing
                                                    Just (MkRecognizedCore (TDArr (TDNat d') (TDCoArr descR')) _ coreS) ->
                                                        case decEqNat d d' of
                                                            No _ -> Nothing
                                                            Yes Refl -> case decEqSysTTyDesc descR descR' of
                                                                Nothing -> Nothing
                                                                Just Refl -> case decEqSkel (descToSkel descR) (skel0 sig rt r) of
                                                                    Just eqR -> Just (MkRecognizedCore descR eqR (STF_CaseRNat (Is d) (Is descR) coreE coreZ coreS))
                                                                    Nothing -> Nothing
                                                    Just _ -> Nothing
                                            Just _ -> Nothing
                        Nothing -> Nothing
                    TDEnum d k ords ->
                        case reveal (skelToDesc tbl (skel0 sig rt r)) of
                            Reveal Nothing _ -> Nothing
                            Reveal (Just descR) eqDesc ->
                                case recognizeEnumRAlts af sig rt tbl modes g alts ords descR ok aok of
                                    Nothing -> Nothing
                                    Just eAlts ->
                                        Just (MkRecognizedCore descR (skelToDescSound tbl (skel0 sig rt r) descR eqDesc) (STF_CaseREnum (Is d) (Is k) (Is ords) (Is descR) coreE eAlts))
                    TDWrap d ord inner -> case checkSingleTagTm ord of
                        Just MkIsSingleTagTm -> case checkOneAlt alts of
                            Just (MkIsOneAlt alt) -> case aok of
                                AltsRCons _ _ dAlt AltsRNil ->
                                    case reveal (skelToDesc tbl (skel0 sig rt r)) of
                                        Reveal Nothing _ -> Nothing
                                        Reveal (Just descR) eqDesc -> case typeOfD sig g alt dAlt of
                                            Is altTyW -> case recognizeCore af sig rt tbl ok modes g alt altTyW dAlt of
                                                Nothing -> Nothing
                                                Just (MkRecognizedCore (TDArr inner' (TDCoArr descR')) _ coreAlt) ->
                                                    case decEqSysTTyDesc inner inner' of
                                                        Nothing -> Nothing
                                                        Just Refl -> case decEqSysTTyDesc descR descR' of
                                                            Nothing -> Nothing
                                                            Just Refl ->
                                                                Just
                                                                    ( MkRecognizedCore
                                                                        descR
                                                                        (skelToDescSound tbl (skel0 sig rt r) descR eqDesc)
                                                                        (STF_CaseRWrap (Is d) (Is inner) (Is descR) coreE coreAlt)
                                                                    )
                                                Just _ -> Nothing
                            Nothing -> Nothing
                        Nothing -> Nothing
                    TDMatch -> Nothing
                    TDArr _ _ -> Nothing
                    TDBox _ -> Nothing
                    TDCoArr _ -> Nothing
                    TDCoArrR _ -> Nothing
    ELet _ a e1 b -> case dh of
        TyLet _ _ de db _ _ -> case recognizeCore af sig rt tbl ok modes g e1 a de of
            Nothing -> Nothing
            Just (MkRecognizedCore descA _ coreE) -> case typeOfD sig (ETerm a : g) b db of
                Is r -> case recognizeCore af sig rt tbl ok (VMNormal descA : modes) (ETerm a : g) b r db of
                    Nothing -> Nothing
                    Just (MkRecognizedCore descR _ coreB) ->
                        case decEqSkel (descToSkel descR) (skel0 sig rt ty) of
                            Just eqSk -> Just (MkRecognizedCore descR eqSk (STF_Let (Is descA) (Is descR) coreE coreB))
                            Nothing -> Nothing
    EFix funTy body -> case af of
        False -> Nothing
        True -> case dh of
            TyFix _ dBody -> case checkPrimRecShape body of
                Nothing -> Nothing
                Just (PRS_Lam _ _ _ _ _ d _ altZ stepBody) ->
                    case dBody of
                        TyLam _ _ (TyCase _ _ _ _ _ (AltsCons _ dZ (AltsCons _ (TyLam _ _ dStep _) AltsNil))) _ ->
                            case reveal (lookupDeclDesc tbl d) of
                                Reveal (Just SDNat) eqTbl ->
                                    case typeOfD sig (ETerm (TCon d) : ETerm funTy : g) altZ dZ of
                                        Is zTy ->
                                            case recognizeCore True sig rt tbl ok (VMNormal (TDNat d) : VMForbidden : modes) (ETerm (TCon d) : ETerm funTy : g) altZ zTy dZ of
                                                Nothing -> Nothing
                                                Just (MkRecognizedCore descRes _ coreZ) ->
                                                    case typeOfD sig (ETerm (TCon d) : ETerm (TCon d) : ETerm funTy : g) stepBody dStep of
                                                        Is sTy ->
                                                            case recognizeCore
                                                                True
                                                                sig
                                                                rt
                                                                tbl
                                                                ok
                                                                (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes)
                                                                (ETerm (TCon d) : ETerm (TCon d) : ETerm funTy : g)
                                                                stepBody
                                                                sTy
                                                                dStep of
                                                                Nothing -> Nothing
                                                                Just (MkRecognizedCore descRes' _ coreStep) ->
                                                                    case decEqSysTTyDesc descRes descRes' of
                                                                        Nothing -> Nothing
                                                                        Just Refl ->
                                                                            case decEqSkel (descToSkel (TDArr (TDNat d) descRes)) (skel0 sig rt ty) of
                                                                                Just eqSk ->
                                                                                    Just
                                                                                        ( MkRecognizedCore
                                                                                            (TDArr (TDNat d) descRes)
                                                                                            eqSk
                                                                                            (STF_PrimRecNat (Is d) (Is descRes) eqTbl coreZ coreStep)
                                                                                        )
                                                                                Nothing -> Nothing
                                _ -> Nothing
                Just (PRS_LamR _ _ _ _ _ _ _ d _ altZ stepBody) ->
                    case dBody of
                        TyLamR _ _ _ (TyCase _ _ _ _ _ (AltsCons _ dZ (AltsCons _ (TyLamR _ _ _ dStep) AltsNil))) ->
                            case reveal (lookupDeclDesc tbl d) of
                                Reveal (Just SDNat) eqTbl ->
                                    case typeOfD sig (ERet (TCon d) : ETerm funTy : g) altZ dZ of
                                        Is zTy ->
                                            case recognizeCore True sig rt tbl ok (VMNormal (TDNat d) : VMForbidden : modes) (ERet (TCon d) : ETerm funTy : g) altZ zTy dZ of
                                                Nothing -> Nothing
                                                Just (MkRecognizedCore descRes _ coreZ) ->
                                                    case typeOfD sig (ERet (TCon d) : ERet (TCon d) : ETerm funTy : g) stepBody dStep of
                                                        Is sTy ->
                                                            case recognizeCore
                                                                True
                                                                sig
                                                                rt
                                                                tbl
                                                                ok
                                                                (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes)
                                                                (ERet (TCon d) : ERet (TCon d) : ETerm funTy : g)
                                                                stepBody
                                                                sTy
                                                                dStep of
                                                                Nothing -> Nothing
                                                                Just (MkRecognizedCore descRes' _ coreStep) ->
                                                                    case decEqSysTTyDesc descRes descRes' of
                                                                        Nothing -> Nothing
                                                                        Just Refl ->
                                                                            case decEqSkel (descToSkel (TDArr (TDNat d) descRes)) (skel0 sig rt ty) of
                                                                                Just eqSk ->
                                                                                    Just
                                                                                        ( MkRecognizedCore
                                                                                            (TDArr (TDNat d) descRes)
                                                                                            eqSk
                                                                                            (STF_PrimRecNatLamR (Is d) (Is descRes) eqTbl coreZ coreStep)
                                                                                        )
                                                                                Nothing -> Nothing
                                _ -> Nothing
                Just (PRS_CaseR _ _ _ _ _ _ _ d _ _ _ altZ stepBody) ->
                    case dBody of
                        TyLamR _ _ _ (TyCaseR _ _ _ _ _ _ _ (AltsRCons _ _ dZ (AltsRCons _ _ (TyLamR _ _ _ dStep) AltsRNil))) ->
                            case reveal (lookupDeclDesc tbl d) of
                                Reveal (Just SDNat) eqTbl ->
                                    case typeOfD sig (ERet (TCon d) : ETerm funTy : g) altZ dZ of
                                        Is zTy ->
                                            case recognizeCore True sig rt tbl ok (VMNormal (TDNat d) : VMForbidden : modes) (ERet (TCon d) : ETerm funTy : g) altZ zTy dZ of
                                                Nothing -> Nothing
                                                Just (MkRecognizedCore (TDCoArr descRes) _ coreZ) ->
                                                    case typeOfD sig (ERet (TCon d) : ERet (TCon d) : ETerm funTy : g) stepBody dStep of
                                                        Is sTy ->
                                                            case recognizeCore
                                                                True
                                                                sig
                                                                rt
                                                                tbl
                                                                ok
                                                                (VMNormal (TDNat d) : VMNormal (TDNat d) : VMRecResult descRes : modes)
                                                                (ERet (TCon d) : ERet (TCon d) : ETerm funTy : g)
                                                                stepBody
                                                                sTy
                                                                dStep of
                                                                Nothing -> Nothing
                                                                Just (MkRecognizedCore (TDCoArr descRes') _ coreStep) ->
                                                                    case decEqSysTTyDesc descRes descRes' of
                                                                        Nothing -> Nothing
                                                                        Just Refl ->
                                                                            case decEqSkel (descToSkel (TDArr (TDNat d) descRes)) (skel0 sig rt ty) of
                                                                                Just eqSk ->
                                                                                    Just
                                                                                        ( MkRecognizedCore
                                                                                            (TDArr (TDNat d) descRes)
                                                                                            eqSk
                                                                                            (STF_PrimRecRNat (Is d) (Is descRes) eqTbl coreZ coreStep)
                                                                                        )
                                                                                Nothing -> Nothing
                                                                Just _ -> Nothing
                                                Just _ -> Nothing
                                _ -> Nothing
    EPack _ _ _ -> Nothing
    EUnpackPack _ _ _ _ _ -> Nothing
    EUnpackCase _ _ _ _ -> Nothing
    EUnpackNested _ _ _ _ -> Nothing
    EUnpack _ _ _ _ _ -> Nothing
    ESubMult _ _ -> Nothing
    EMultOne -> Nothing
    EMultMany -> Nothing
    EMultMul _ _ -> Nothing
    ESize0 -> Nothing
    ESizeUp _ -> Nothing
    ESizeMax _ _ -> Nothing
    ESizeFin _ -> Nothing
    ESizeInfty -> Nothing
    ESizeOrdLam _ _ -> Nothing
    ESizeSubLam _ _ _ -> Nothing
    ESizeOrdApp _ _ -> Nothing
    ESizeSubApp _ _ -> Nothing
    EDelay _ _ _ _ -> Nothing
    EForce _ _ _ -> Nothing
    ECoerceSize _ _ -> Nothing
    EPrivateField _ _ _ -> Nothing
    EObservedCase _ _ _ _ _ -> Nothing
    EObservedField _ _ _ -> Nothing
    ESolo _ -> Nothing
    ECaseSolo _ _ -> Nothing
    EIntAdd _ _ _ -> Nothing
    ECaseLit _ _ _ _ _ -> Nothing
    ELit _ -> Nothing
    ETy _ -> Nothing
    EAbsurd _ _ -> Nothing

recognizeCoreApp ::
    foreach (allowFix :: Bool) (sig :: Sig) (rt :: RoleTable) (tbl :: SysTSigTable) ->
    SysTSigOk sig rt tbl ->
    foreach (modes :: List VarMode) (g :: List Entry) (f :: Expr) (arg :: Expr) (ty :: Ty) ->
    HasType sig g (EApp f arg) ty ->
    Maybe (RecognizedCore allowFix sig rt tbl modes g (EApp f arg) ty)
recognizeCoreApp af sig rt tbl ok modes g f arg ty (TyApp df dArg) =
    case typeOfD sig g f df of
        Is fTy -> case typeOfD sig g arg dArg of
            Is aTy -> case recognizeCore af sig rt tbl ok modes g f fTy df of
                Nothing -> Nothing
                Just (MkRecognizedCore (TDArr descA descB) _ coreF) ->
                    case recognizeCore af sig rt tbl ok modes g arg aTy dArg of
                        Nothing -> Nothing
                        Just (MkRecognizedCore descA' _ coreArg) ->
                            case decEqSysTTyDesc descA descA' of
                                Nothing -> Nothing
                                Just Refl -> case decEqSkel (descToSkel descB) (skel0 sig rt ty) of
                                    Just eqSk -> Just (MkRecognizedCore descB eqSk (STF_App (Is descA) (Is descB) coreF coreArg))
                                    Nothing -> Nothing
                Just _ -> Nothing
recognizeCoreApp af sig rt tbl ok modes g f arg ty (TyAppR df dArg) =
    case typeOfD sig g f df of
        Is fTy -> case typeOfD sig g arg dArg of
            Is aTy -> case recognizeCore af sig rt tbl ok modes g f fTy df of
                Nothing -> Nothing
                Just (MkRecognizedCore (TDArr descA descB) _ coreF) ->
                    case recognizeCore af sig rt tbl ok modes g arg aTy dArg of
                        Nothing -> Nothing
                        Just (MkRecognizedCore descA' _ coreArg) ->
                            case decEqSysTTyDesc descA descA' of
                                Nothing -> Nothing
                                Just Refl -> case decEqSkel (descToSkel descB) (skel0 sig rt ty) of
                                    Just eqSk -> Just (MkRecognizedCore descB eqSk (STF_App (Is descA) (Is descB) coreF coreArg))
                                    Nothing -> Nothing
                Just _ -> Nothing

-- | Paired Level-0 'LogicalHasType' and Layer-1 'SystemTFragment' witness for a closed term.
type RecognizedLogicalSysT :: Sig -> Expr -> Ty -> Type
data RecognizedLogicalSysT sig e ty where
    MkRecognizedLogicalSysT ::
        LogicalHasType sig [] L0 e ty ->
        SystemTFragment sig [] e ty ->
        RecognizedLogicalSysT sig e ty

-- | Total fail-closed Layer-1 recognizer on a closed 'LogicalHasType sig [] L0 e ty' derivation.
recognizeSystemTFragment ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    LogicalHasType sig [] L0 e ty ->
    Maybe (SystemTFragment sig [] e ty)
recognizeSystemTFragment sig e ty lws dl =
    case checkSysTSig sig lws of
        MkRecognizedSysTSig rt tbl ws ls lr ok ->
            case recognizeCore False sig rt tbl ok [] [] e ty (logicalToHasType sig dl) of
                Nothing -> Nothing
                Just (MkRecognizedCore desc eqSk core) ->
                    Just (MkSystemTFragment rt tbl [] desc MFCNil ws ls lr ok eqSk core)

-- | Total fail-closed Layer-1 recognizer lifting a closed 'HasType sig [] e ty' under 'LogicalWfSig'.
recognizeLogicalSystemT ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    HasType sig [] e ty ->
    Maybe (RecognizedLogicalSysT sig e ty)
recognizeLogicalSystemT sig e ty lws dh =
    case recognizeLogicalHasType0 sig e ty dh of
        Nothing -> Nothing
        Just dl -> case recognizeSystemTFragment sig e ty lws dl of
            Nothing -> Nothing
            Just frag -> Just (MkRecognizedLogicalSysT dl frag)

-- | Total fail-closed Layer-2 recognizer accepting Layer 1 plus primitive-recursive 'Nat' recursion.
recognizeSystemTExt ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    HasType sig [] e ty ->
    Maybe (SystemTExtFragment sig [] e ty)
recognizeSystemTExt sig e ty lws dh =
    case checkSysTSig sig lws of
        MkRecognizedSysTSig rt tbl ws ls lr ok ->
            case recognizeCore True sig rt tbl ok [] [] e ty dh of
                Nothing -> Nothing
                Just (MkRecognizedCore desc eqSk core) ->
                    Just (MkSystemTExtFragment rt tbl [] desc MFCNil ws ls lr ok eqSk core)

-- | Top-level Layer-1 recognizer checking strict positivity ('checkLogicalSig') first (rejects @Omega@).
recognizeClosedSystemT ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    WfSig sig ->
    HasType sig [] e ty ->
    Maybe (RecognizedLogicalSysT sig e ty)
recognizeClosedSystemT sig e ty ws dh =
    case checkLogicalSig sig of
        Nothing -> Nothing
        Just ls -> recognizeLogicalSystemT sig e ty (mkLogicalWfSig sig ws ls) dh

-- | Top-level Layer-2 recognizer checking strict positivity ('checkLogicalSig') first (rejects @Omega@).
recognizeClosedSystemTExt ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    WfSig sig ->
    HasType sig [] e ty ->
    Maybe (SystemTExtFragment sig [] e ty)
recognizeClosedSystemTExt sig e ty ws dh =
    case checkLogicalSig sig of
        Nothing -> Nothing
        Just ls -> recognizeSystemTExt sig e ty (mkLogicalWfSig sig ws ls) dh
