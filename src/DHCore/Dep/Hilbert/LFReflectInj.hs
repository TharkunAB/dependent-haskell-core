{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | O(K) linear injectivity proofs for the LF encoding of Dependent Core syntax
("DHCore.Dep.Hilbert.LFReflectSyntax") via left-inverse decoders.

For every syntax sort @X@, we prove:

  1. @decodeEncodeXOnly :: decodeX (encodeX x) :~: Just y -> x :~: y@ (total for
     ALL @x :: X@, including unsupported constructors which map to 'cUnsupported'
     and decode to 'Nothing').
  2. @encodeXInj :: SupX x1 -> encodeX x1 :~: encodeX x2 -> x1 :~: x2@ in 3 lines
     from @decodeEncodeXOnly@, avoiding @O(K^2)@ off-diagonal constructor cases.
-}
module DHCore.Dep.Hilbert.LFReflectInj (
    -- * Prefix index alignment for (synChunk ChunkA)..D
    AllSynIndices (..),
    FoundSynAt (..),
    addBase (..),
    lenSynList (..),
    allSynIndicesA,
    allSynIndicesB,
    allSynIndicesC,
    allSynIndicesD,
    synRulesA,
    synRulesB,
    synRulesC,
    synRulesD,
    lookupSynRuleAt,
    decodeEncodeSynRule,
    decodeEncodeFam,
    famNatInj,

    -- * Supported-fragment witnesses (1-line Refl constructors)
    SupKind,
    SupKinds,
    SupTy,
    SupTys,
    SupCo,
    SupCos,
    SupRCo,
    SupRArg,
    SupRArgs,
    SupExpr,
    SupExprs,
    SupRepl,
    SupArg,
    SupArgs,
    SupEntry,
    SupCtx,
    SupSlot,
    SupSlots,
    SupCon,
    SupCons,
    SupDecl,
    supNat,
    supMayNat,
    supBool,
    supMatchFlag,
    supRetVis,
    supSlotTag,
    supSlotTags,
    supKType,
    supKTy,
    supKFun,
    supKindsNil,
    supKindsCons,
    supTVar,
    supTMatchability,
    supTArr,
    supTAll,
    supTPi,
    supTCoArr,
    supTCoArrR,
    supTCon,
    supTApp,
    supTPro,
    supTTm,
    supTysNil,
    supTysCons,
    supCoVar,
    supCoRefl,
    supCoSym,
    supCoTrans,
    supCoCon,
    supCoApp,
    supCoPro,
    supCoNth,
    supCoArr,
    supCoAll,
    supCosNil,
    supCosCons,
    supRCoVar,
    supRCoRefl,
    supRCoSym,
    supRCoTrans,
    supRCoSub,
    supRCoNew,
    supRCoArr,
    supRCoAll,
    supRANom,
    supRARep,
    supRAPhant,
    supRArgsNil,
    supRArgsCons,
    supEVar,
    supEMatch,
    supELam,
    supELamR,
    supEApp,
    supETLam,
    supETApp,
    supECoLam,
    supECoLamR,
    supECoApp,
    supECoAppR,
    supECast,
    supECastR,
    supECon,
    supECase,
    supECaseMatch,
    supECaseR,
    supELet,
    supEFix,
    supETy,
    supEAbsurd,
    supExprsNil,
    supExprsCons,
    supRepl,
    supArgTy,
    supArgCo,
    supArgsNil,
    supArgsCons,
    supEType,
    supETerm,
    supERet,
    supECoer,
    supECoerR,
    supETypeR,
    supCtxNil,
    supCtxCons,
    supSEx,
    supSEq,
    supSEqR,
    supSField,
    supSlotsNil,
    supSlotsCons,
    supMkCon,
    supConsNil,
    supConsCons,
    supMkDecl,
    supMkNewDecl,
    supMatchableTy,
    supUnmatchableTy,
    supUnitBody,
    supLowerRepl,

    -- * Linear O(K) injectivity theorems
    encodeNatInj,
    encodeMayNatInj,
    encodeBoolInj,
    encodeMatchFlagInj,
    encodeRetVisInj,
    encodeSlotTagInj,
    encodeSlotTagsInj,
    encodeKindInj,
    encodeKindsInj,
    encodeTyInj,
    encodeTysInj,
    encodeCoInj,
    encodeCosInj,
    encodeRCoInj,
    encodeRArgInj,
    encodeRArgsInj,
    encodeExprInj,
    encodeExprsInj,
    encodeReplInj,
    encodeArgInj,
    encodeArgsInj,
    encodeEntryInj,
    encodeCtxInj,
    encodeSlotInj,
    encodeSlotsInj,
    encodeConInj,
    encodeConsInj,
    encodeDeclInj,
) where

import DHCore.Dep.Hilbert.LFReflectSig (mapSynFams (..))
import DHCore.Dep.Hilbert.LFReflectSyntax
import DHCore.Dep.Hilbert.LFSyntax (LFFam (..), LFObj (..), lookupFam (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Slot (..))
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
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
    matchableTy (..),
    unitBody (..),
    unmatchableTy (..),
 )
import DHCore.Dep.Typing (Entry (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

cong :: forall {a :: Type} {b :: Type} (f :: a -> b) {x :: a} {y :: a}. x :~: y -> f x :~: f y
cong Refl = Refl

sym :: forall {a :: Type} {x :: a} {y :: a}. x :~: y -> y :~: x
sym Refl = Refl

trans :: forall {a :: Type} {x :: a} {y :: a} {z :: a}. x :~: y -> y :~: z -> x :~: z
trans Refl Refl = Refl

justInj :: forall {a :: Type} {x :: a} {y :: a}. Just x :~: Just y -> x :~: y
justInj Refl = Refl

--------------------------------------------------------------------------------
-- Alignment of allSynRules indices (0..109)
--------------------------------------------------------------------------------

-- | Proof that each 'SynRule' in a list sits at its exact 'synRuleNat' position from @base@.
type AllSynIndices :: Nat -> List SynRule -> Type
data AllSynIndices base rs where
    ASINil :: AllSynIndices base []
    ASICons :: synRuleNat r :~: base -> AllSynIndices (Succ base) rs -> AllSynIndices base (r : rs)

lenSynList :: List SynRule -> Nat
lenSynList [] = Zero
lenSynList (_ : rs) = Succ (lenSynList rs)

-- | 10 consecutive 'ASICons' steps (keeps each chunk compact and well under default reduction depth).
asi10 ::
    synRuleNat r0 :~: b ->
    synRuleNat r1 :~: Succ b ->
    synRuleNat r2 :~: Succ (Succ b) ->
    synRuleNat r3 :~: Succ (Succ (Succ b)) ->
    synRuleNat r4 :~: Succ (Succ (Succ (Succ b))) ->
    synRuleNat r5 :~: Succ (Succ (Succ (Succ (Succ b)))) ->
    synRuleNat r6 :~: Succ (Succ (Succ (Succ (Succ (Succ b))))) ->
    synRuleNat r7 :~: Succ (Succ (Succ (Succ (Succ (Succ (Succ b)))))) ->
    synRuleNat r8 :~: Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ b))))))) ->
    synRuleNat r9 :~: Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ b)))))))) ->
    AllSynIndices (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ b)))))))))) rs ->
    AllSynIndices b (r0 : r1 : r2 : r3 : r4 : r5 : r6 : r7 : r8 : r9 : rs)
asi10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 rest =
    ASICons e0 (ASICons e1 (ASICons e2 (ASICons e3 (ASICons e4 (ASICons e5 (ASICons e6 (ASICons e7 (ASICons e8 (ASICons e9 rest)))))))))

synRulesA :: SigTag -> List SynRule
synRulesA MkSigTag = synChunk ChunkA

synRulesB :: SigTag -> List SynRule
synRulesB MkSigTag = synChunk ChunkB

synRulesC :: SigTag -> List SynRule
synRulesC MkSigTag = synChunk ChunkC

synRulesD :: SigTag -> List SynRule
synRulesD MkSigTag = synChunk ChunkD

allSynIndicesA :: AllSynIndices Zero (synRulesA MkSigTag)
allSynIndicesA =
    asi10
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        ( asi10
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            (asi10 Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl ASINil)
        )

allSynIndicesB :: AllSynIndices (addBase Zero (lenSynList (synRulesA MkSigTag))) (synRulesB MkSigTag)
allSynIndicesB =
    asi10
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        ( asi10
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            (asi10 Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl ASINil)
        )

allSynIndicesC :: AllSynIndices (addBase (addBase Zero (lenSynList (synRulesA MkSigTag))) (lenSynList (synRulesB MkSigTag))) (synRulesC MkSigTag)
allSynIndicesC =
    asi10
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        ( asi10
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            Refl
            (asi10 Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl ASINil)
        )

allSynIndicesD :: AllSynIndices (addBase (addBase (addBase Zero (lenSynList (synRulesA MkSigTag))) (lenSynList (synRulesB MkSigTag))) (lenSynList (synRulesC MkSigTag))) (synRulesD MkSigTag)
allSynIndicesD =
    asi10
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        (asi10 Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl ASINil)

-- | Helper pairing a found 'SynRule' with its index equality and family equality.
type FoundSynAt :: Nat -> LFFam -> Type
data FoundSynAt idx fam where
    FoundSynAt :: foreach (r :: SynRule) -> synRuleNat r :~: idx -> fam :~: synRuleFam r -> FoundSynAt idx fam

-- | Looking up @c@ in @mapSynFams rs@ recovers the exact 'SynRule' and proves @synRuleNat r :~: addBase base c@.
lookupSynRuleAt ::
    foreach (base :: Nat) (rs :: List SynRule) (c :: Nat) (fam :: LFFam) ->
    AllSynIndices base rs ->
    lookupFam c (mapSynFams rs) :~: Just fam ->
    FoundSynAt (addBase base c) fam
lookupSynRuleAt _ [] _ _ ASINil eq = case eq of {}
lookupSynRuleAt base (r : _) Zero _ (ASICons eqIdx _) eq = case eq of Refl -> FoundSynAt r eqIdx Refl
lookupSynRuleAt base (_ : rs) (Succ c) fam (ASICons _ rest) eq = lookupSynRuleAt (Succ base) rs c fam rest eq

addBase :: Nat -> Nat -> Nat
addBase base Zero = base
addBase base (Succ c) = addBase (Succ base) c

-- | Decoding 'synRuleNat' always recovers the exact 'SynRule'.
decodeEncodeSynRule :: foreach (r :: SynRule) -> decodeSynRule (synRuleNat r) :~: Just r
decodeEncodeSynRule SZero = Refl
decodeEncodeSynRule SSucc = Refl
decodeEncodeSynRule SMayNatNothing = Refl
decodeEncodeSynRule SMayNatJust = Refl
decodeEncodeSynRule SBoolFalse = Refl
decodeEncodeSynRule SBoolTrue = Refl
decodeEncodeSynRule SMatchable = Refl
decodeEncodeSynRule SUnmatchable = Refl
decodeEncodeSynRule SRequired = Refl
decodeEncodeSynRule SSpecified = Refl
decodeEncodeSynRule SInferred = Refl
decodeEncodeSynRule SDictionary = Refl
decodeEncodeSynRule STagTy = Refl
decodeEncodeSynRule STagTyK = Refl
decodeEncodeSynRule STagTyArr = Refl
decodeEncodeSynRule STagCo = Refl
decodeEncodeSynRule STagTm = Refl
decodeEncodeSynRule STagPrim = Refl
decodeEncodeSynRule SSlotTagsNil = Refl
decodeEncodeSynRule SSlotTagsCons = Refl
decodeEncodeSynRule SKType = Refl
decodeEncodeSynRule SKTy = Refl
decodeEncodeSynRule SKFun = Refl
decodeEncodeSynRule SKindsNil = Refl
decodeEncodeSynRule SKindsCons = Refl
decodeEncodeSynRule STVar = Refl
decodeEncodeSynRule STMatchability = Refl
decodeEncodeSynRule STArr = Refl
decodeEncodeSynRule STAll = Refl
decodeEncodeSynRule STPi = Refl
decodeEncodeSynRule STCoArr = Refl
decodeEncodeSynRule STCoArrR = Refl
decodeEncodeSynRule STCon = Refl
decodeEncodeSynRule STApp = Refl
decodeEncodeSynRule STPro = Refl
decodeEncodeSynRule STTm = Refl
decodeEncodeSynRule STysNil = Refl
decodeEncodeSynRule STysCons = Refl
decodeEncodeSynRule SCoVar = Refl
decodeEncodeSynRule SCoRefl = Refl
decodeEncodeSynRule SCoSym = Refl
decodeEncodeSynRule SCoTrans = Refl
decodeEncodeSynRule SCoCon = Refl
decodeEncodeSynRule SCoApp = Refl
decodeEncodeSynRule SCoPro = Refl
decodeEncodeSynRule SCoNth = Refl
decodeEncodeSynRule SCoArr = Refl
decodeEncodeSynRule SCoAll = Refl
decodeEncodeSynRule SCosNil = Refl
decodeEncodeSynRule SCosCons = Refl
decodeEncodeSynRule SRCoVar = Refl
decodeEncodeSynRule SRCoRefl = Refl
decodeEncodeSynRule SRCoSym = Refl
decodeEncodeSynRule SRCoTrans = Refl
decodeEncodeSynRule SRCoSub = Refl
decodeEncodeSynRule SRCoNew = Refl
decodeEncodeSynRule SRCoArr = Refl
decodeEncodeSynRule SRCoAll = Refl
decodeEncodeSynRule SRANom = Refl
decodeEncodeSynRule SRARep = Refl
decodeEncodeSynRule SRAPhant = Refl
decodeEncodeSynRule SRArgsNil = Refl
decodeEncodeSynRule SRArgsCons = Refl
decodeEncodeSynRule SEVar = Refl
decodeEncodeSynRule SEMatch = Refl
decodeEncodeSynRule SELam = Refl
decodeEncodeSynRule SELamR = Refl
decodeEncodeSynRule SEApp = Refl
decodeEncodeSynRule SETLam = Refl
decodeEncodeSynRule SETApp = Refl
decodeEncodeSynRule SECoLam = Refl
decodeEncodeSynRule SECoLamR = Refl
decodeEncodeSynRule SECoApp = Refl
decodeEncodeSynRule SECoAppR = Refl
decodeEncodeSynRule SECast = Refl
decodeEncodeSynRule SECastR = Refl
decodeEncodeSynRule SECon = Refl
decodeEncodeSynRule SECase = Refl
decodeEncodeSynRule SECaseMatch = Refl
decodeEncodeSynRule SECaseR = Refl
decodeEncodeSynRule SELet = Refl
decodeEncodeSynRule SEFix = Refl
decodeEncodeSynRule SETy = Refl
decodeEncodeSynRule SEAbsurd = Refl
decodeEncodeSynRule SExprsNil = Refl
decodeEncodeSynRule SExprsCons = Refl
decodeEncodeSynRule SRepl = Refl
decodeEncodeSynRule SArgTy = Refl
decodeEncodeSynRule SArgCo = Refl
decodeEncodeSynRule SArgsNil = Refl
decodeEncodeSynRule SArgsCons = Refl
decodeEncodeSynRule SEType = Refl
decodeEncodeSynRule SETerm = Refl
decodeEncodeSynRule SERet = Refl
decodeEncodeSynRule SECoer = Refl
decodeEncodeSynRule SECoerR = Refl
decodeEncodeSynRule SETypeR = Refl
decodeEncodeSynRule SCtxNil = Refl
decodeEncodeSynRule SCtxCons = Refl
decodeEncodeSynRule SSEx = Refl
decodeEncodeSynRule SSEq = Refl
decodeEncodeSynRule SSEqR = Refl
decodeEncodeSynRule SSField = Refl
decodeEncodeSynRule SSlotsNil = Refl
decodeEncodeSynRule SSlotsCons = Refl
decodeEncodeSynRule SMkCon = Refl
decodeEncodeSynRule SConsNil = Refl
decodeEncodeSynRule SConsCons = Refl
decodeEncodeSynRule SMkDecl = Refl
decodeEncodeSynRule SMkNewDecl = Refl

--------------------------------------------------------------------------------

-- | Decoding famNat recovers the exact CoreFam.
decodeEncodeFam :: foreach (f :: CoreFam) -> decodeFam (famNat f) :~: Just f
decodeEncodeFam FNat = Refl
decodeEncodeFam FMayNat = Refl
decodeEncodeFam FBool = Refl
decodeEncodeFam FMatchFlag = Refl
decodeEncodeFam FRetVis = Refl
decodeEncodeFam FSlotTag = Refl
decodeEncodeFam FSlotTags = Refl
decodeEncodeFam FKind = Refl
decodeEncodeFam FKinds = Refl
decodeEncodeFam FTy = Refl
decodeEncodeFam FTys = Refl
decodeEncodeFam FCo = Refl
decodeEncodeFam FCos = Refl
decodeEncodeFam FRCo = Refl
decodeEncodeFam FRArg = Refl
decodeEncodeFam FRArgs = Refl
decodeEncodeFam FExpr = Refl
decodeEncodeFam FExprs = Refl
decodeEncodeFam FRepl = Refl
decodeEncodeFam FArg = Refl
decodeEncodeFam FArgs = Refl
decodeEncodeFam FEntry = Refl
decodeEncodeFam FCtx = Refl
decodeEncodeFam FSlot = Refl
decodeEncodeFam FSlots = Refl
decodeEncodeFam FCon = Refl
decodeEncodeFam FCons = Refl
decodeEncodeFam FDecl = Refl
decodeEncodeFam FHasType = Refl
decodeEncodeFam FHasKind = Refl
decodeEncodeFam FWfKind = Refl
decodeEncodeFam FCoHas = Refl
decodeEncodeFam FRCoHas = Refl
decodeEncodeFam FLookupEntry = Refl
decodeEncodeFam FSigLookup = Refl
decodeEncodeFam FLookupCon = Refl
decodeEncodeFam FLookupTy = Refl
decodeEncodeFam FTypeRetKind = Refl
decodeEncodeFam FFieldsOf = Refl
decodeEncodeFam FKArgs = Refl
decodeEncodeFam FKFields = Refl
decodeEncodeFam FCoArgs = Refl
decodeEncodeFam FSlotsOk = Refl
decodeEncodeFam FAltsOk = Refl
decodeEncodeFam FAltsROk = Refl
decodeEncodeFam FNeq = Refl
decodeEncodeFam FApart = Refl
decodeEncodeFam FShiftVar = Refl
decodeEncodeFam FThick = Refl
decodeEncodeFam FShiftKind = Refl
decodeEncodeFam FShiftTy = Refl
decodeEncodeFam FShiftTys = Refl
decodeEncodeFam FShiftCo = Refl
decodeEncodeFam FShiftCos = Refl
decodeEncodeFam FShiftRCo = Refl
decodeEncodeFam FShiftRArg = Refl
decodeEncodeFam FShiftRArgs = Refl
decodeEncodeFam FShiftE = Refl
decodeEncodeFam FShiftEs = Refl
decodeEncodeFam FShiftRepl = Refl
decodeEncodeFam FShiftArg = Refl
decodeEncodeFam FShiftArgs = Refl
decodeEncodeFam FShiftEntry = Refl
decodeEncodeFam FSubstVar = Refl
decodeEncodeFam FSubstKind = Refl
decodeEncodeFam FSubstTy = Refl
decodeEncodeFam FSubstTys = Refl
decodeEncodeFam FSubstEVar = Refl
decodeEncodeFam FSubstE = Refl
decodeEncodeFam FSubstEs = Refl
decodeEncodeFam FSubstCoVar = Refl
decodeEncodeFam FSubstCo = Refl
decodeEncodeFam FSubstCos = Refl
decodeEncodeFam FSubstRCoVar = Refl
decodeEncodeFam FSubstRCo = Refl
decodeEncodeFam FSubstRArg = Refl
decodeEncodeFam FSubstRArgs = Refl
decodeEncodeFam FArgAt = Refl
decodeEncodeFam FArgTy = Refl
decodeEncodeFam FSubstParamsKindD = Refl
decodeEncodeFam FSubstParamsD = Refl
decodeEncodeFam FSubstParamsListD = Refl
decodeEncodeFam FSubstParamsED = Refl
decodeEncodeFam FSubstParamsEsD = Refl
decodeEncodeFam FFreshIndex = Refl
decodeEncodeFam FFreshBoth = Refl
decodeEncodeFam FFreshFlagK = Refl
decodeEncodeFam FFreshFlagTy = Refl
decodeEncodeFam FFreshFlagTys = Refl
decodeEncodeFam FFreshFlagE = Refl
decodeEncodeFam FFreshFlagEs = Refl
decodeEncodeFam FAllTagTmLen = Refl
decodeEncodeFam FReflect = Refl
decodeEncodeFam FReflects = Refl
decodeEncodeFam FTagsTmTys = Refl
decodeEncodeFam FUnreflect = Refl
decodeEncodeFam FUnreflects = Refl
decodeEncodeFam FApplyTyArgs = Refl
decodeEncodeFam FRevAppendTys = Refl
decodeEncodeFam FTyArgs = Refl
decodeEncodeFam FSlotOrder = Refl
decodeEncodeFam FDeclKind = Refl
decodeEncodeFam FRelEntry = Refl
decodeEncodeFam FRelCtx = Refl
decodeEncodeFam FMkRetFun = Refl
decodeEncodeFam FGaltTy = Refl
decodeEncodeFam FAltTy = Refl

-- | Linear injectivity of 'famNat' (1 line from 'decodeEncodeFam').
famNatInj :: foreach (f1 :: CoreFam) (f2 :: CoreFam) -> famNat f1 :~: famNat f2 -> f1 :~: f2
famNatInj f1 f2 Refl = justInj (trans (sym (decodeEncodeFam f1)) (decodeEncodeFam f2))

-- Supported-fragment witnesses
--------------------------------------------------------------------------------

type SupKind (k :: Kind) = decodeKind (encodeKind k) :~: Just k
type SupKinds (ks :: List Kind) = decodeKinds (encodeKinds ks) :~: Just ks
type SupTy (t :: Ty) = decodeTy (encodeTy t) :~: Just t
type SupTys (ts :: List Ty) = decodeTys (encodeTys ts) :~: Just ts
type SupCo (c :: Co) = decodeCo (encodeCo c) :~: Just c
type SupCos (cs :: List Co) = decodeCos (encodeCos cs) :~: Just cs
type SupRCo (r :: RCo) = decodeRCo (encodeRCo r) :~: Just r
type SupRArg (a :: RArg) = decodeRArg (encodeRArg a) :~: Just a
type SupRArgs (as :: List RArg) = decodeRArgs (encodeRArgs as) :~: Just as
type SupExpr (e :: Expr) = decodeExpr (encodeExpr e) :~: Just e
type SupExprs (es :: List Expr) = decodeExprs (encodeExprs es) :~: Just es
type SupRepl (s :: Repl) = decodeRepl (encodeRepl s) :~: Just s
type SupArg (a :: Arg) = decodeArg (encodeArg a) :~: Just a
type SupArgs (as :: List Arg) = decodeArgs (encodeArgs as) :~: Just as
type SupEntry (en :: Entry) = decodeEntry (encodeEntry en) :~: Just en
type SupCtx (g :: List Entry) = decodeCtx (encodeCtx g) :~: Just g
type SupSlot (s :: Slot) = decodeSlot (encodeSlot s) :~: Just s
type SupSlots (ss :: List Slot) = decodeSlots (encodeSlots ss) :~: Just ss
type SupCon (c :: Con) = decodeCon (encodeCon c) :~: Just c
type SupCons (cs :: List Con) = decodeCons (encodeCons cs) :~: Just cs
type SupDecl (d :: Decl) = decodeDecl (encodeDecl d) :~: Just d

supNat :: foreach (n :: Nat) -> decodeNat (encodeNat n) :~: Just n
supNat Zero = Refl
supNat (Succ n) = case supNat n of Refl -> Refl

supMayNat :: foreach (m :: Maybe Nat) -> decodeMayNat (encodeMayNat m) :~: Just m
supMayNat Nothing = Refl
supMayNat (Just n) = case supNat n of Refl -> Refl

supBool :: foreach (b :: Bool) -> decodeBool (encodeBool b) :~: Just b
supBool False = Refl
supBool True = Refl

supMatchFlag :: foreach (m :: MatchFlag) -> decodeMatchFlag (encodeMatchFlag m) :~: Just m
supMatchFlag Matchable = Refl
supMatchFlag Unmatchable = Refl

supRetVis :: foreach (v :: RetVis) -> decodeRetVis (encodeRetVis v) :~: Just v
supRetVis Required = Refl
supRetVis Specified = Refl
supRetVis Inferred = Refl
supRetVis Dictionary = Refl

supSlotTag :: foreach (t :: SlotTag) -> decodeSlotTag (encodeSlotTag t) :~: Just t
supSlotTag TagTy = Refl
supSlotTag TagTyK = Refl
supSlotTag TagTyArr = Refl
supSlotTag TagCo = Refl
supSlotTag TagTm = Refl
supSlotTag TagPrim = Refl

supSlotTags :: foreach (ts :: List SlotTag) -> decodeSlotTags (encodeSlotTags ts) :~: Just ts
supSlotTags [] = Refl
supSlotTags (t : ts) = case supSlotTag t of Refl -> case supSlotTags ts of Refl -> Refl

supKType :: SupKind KType
supKType = Refl

supKTy :: SupTy a -> SupKind (KTy a)
supKTy Refl = Refl

supKFun :: SupTy m -> SupKind k1 -> SupKind k2 -> SupKind (KFun m k1 k2)
supKFun Refl Refl Refl = Refl

supKindsNil :: SupKinds []
supKindsNil = Refl

supKindsCons :: SupKind k -> SupKinds ks -> SupKinds (k : ks)
supKindsCons Refl Refl = Refl

supTVar :: foreach (x :: Nat) -> SupTy (TVar x)
supTVar x = case supNat x of Refl -> Refl

supTMatchability :: SupTy TMatchability
supTMatchability = Refl

supTArr :: SupTy mf -> SupTy a -> SupTy b -> SupTy (TArr ModeP mf TMultMany a b)
supTArr Refl Refl Refl = Refl

supTAll :: SupTy mf -> SupKind k -> SupTy b -> SupTy (TAll ModeP mf k b)
supTAll Refl Refl Refl = Refl

supTPi :: foreach (v :: RetVis) -> SupTy a -> SupTy b -> SupTy (TPi ModeP v TMultMany a b)
supTPi v Refl Refl = case supRetVis v of Refl -> Refl

supTCoArr :: SupTy t1 -> SupTy t2 -> SupTy b -> SupTy (TCoArr t1 t2 b)
supTCoArr Refl Refl Refl = Refl

supTCoArrR :: SupTy t1 -> SupTy t2 -> SupTy b -> SupTy (TCoArrR t1 t2 b)
supTCoArrR Refl Refl Refl = Refl

supTCon :: foreach (d :: Nat) -> SupTy (TCon d)
supTCon d = case supNat d of Refl -> Refl

supTApp :: SupTy f -> SupTy a -> SupTy (TApp f a)
supTApp Refl Refl = Refl

supTPro :: foreach (d :: Nat) (i :: Nat) -> SupTys ts -> SupTys fs -> SupTy (TPro d i ts fs)
supTPro d i Refl Refl = case supNat d of Refl -> case supNat i of Refl -> Refl

supTTm :: SupExpr e -> SupTy (TTm e)
supTTm Refl = Refl

supTysNil :: SupTys []
supTysNil = Refl

supTysCons :: SupTy t -> SupTys ts -> SupTys (t : ts)
supTysCons Refl Refl = Refl

supCoVar :: foreach (x :: Nat) -> SupCo (CoVar x)
supCoVar x = case supNat x of Refl -> Refl

supCoRefl :: SupTy t -> SupCo (CoRefl t)
supCoRefl Refl = Refl

supCoSym :: SupCo c -> SupCo (CoSym c)
supCoSym Refl = Refl

supCoTrans :: SupCo c1 -> SupCo c2 -> SupCo (CoTrans c1 c2)
supCoTrans Refl Refl = Refl

supCoCon :: foreach (d :: Nat) -> SupCos cs -> SupCo (CoCon d cs)
supCoCon d Refl = case supNat d of Refl -> Refl

supCoApp :: SupCo c1 -> SupCo c2 -> SupCo (CoApp c1 c2)
supCoApp Refl Refl = Refl

supCoPro :: foreach (d :: Nat) (i :: Nat) -> SupTys ts -> SupCos cs -> SupCo (CoPro d i ts cs)
supCoPro d i Refl Refl = case supNat d of Refl -> case supNat i of Refl -> Refl

supCoNth :: foreach (k :: Nat) -> SupCo c -> SupCo (CoNth k c)
supCoNth k Refl = case supNat k of Refl -> Refl

supCoArr :: SupTy mf -> SupCo c1 -> SupCo c2 -> SupCo (CoArr ModeP mf (CoRefl TMultMany) c1 c2)
supCoArr Refl Refl Refl = Refl

supCoAll :: SupTy mf -> SupKind k -> SupCo c -> SupCo (CoAll ModeP mf k c)
supCoAll Refl Refl Refl = Refl

supCosNil :: SupCos []
supCosNil = Refl

supCosCons :: SupCo c -> SupCos cs -> SupCos (c : cs)
supCosCons Refl Refl = Refl

supRCoVar :: foreach (x :: Nat) -> SupRCo (RCoVar x)
supRCoVar x = case supNat x of Refl -> Refl

supRCoRefl :: SupTy t -> SupRCo (RCoRefl t)
supRCoRefl Refl = Refl

supRCoSym :: SupRCo r -> SupRCo (RCoSym r)
supRCoSym Refl = Refl

supRCoTrans :: SupRCo r1 -> SupRCo r2 -> SupRCo (RCoTrans r1 r2)
supRCoTrans Refl Refl = Refl

supRCoSub :: SupCo c -> SupRCo (RCoSub c)
supRCoSub Refl = Refl

supRCoNew :: foreach (d :: Nat) -> SupTys ts -> SupRCo (RCoNew d ts)
supRCoNew d Refl = case supNat d of Refl -> Refl

supRCoArr :: SupTy mf -> SupRCo r1 -> SupRCo r2 -> SupRCo (RCoArr ModeP mf (CoRefl TMultMany) r1 r2)
supRCoArr Refl Refl Refl = Refl

supRCoAll :: SupTy mf -> SupKind k -> SupRCo r -> SupRCo (RCoAll ModeP mf k r)
supRCoAll Refl Refl Refl = Refl

supRANom :: SupCo c -> SupRArg (RANom c)
supRANom Refl = Refl

supRARep :: SupRCo r -> SupRArg (RARep r)
supRARep Refl = Refl

supRAPhant :: SupTy t1 -> SupTy t2 -> SupRArg (RAPhant t1 t2)
supRAPhant Refl Refl = Refl

supRArgsNil :: SupRArgs []
supRArgsNil = Refl

supRArgsCons :: SupRArg a -> SupRArgs as -> SupRArgs (a : as)
supRArgsCons Refl Refl = Refl

supEVar :: foreach (x :: Nat) -> SupExpr (EVar x)
supEVar x = case supNat x of Refl -> Refl

supEMatch :: foreach (m :: MatchFlag) -> SupExpr (EMatch m)
supEMatch m = case supMatchFlag m of Refl -> Refl

supELam :: SupTy a -> SupExpr b -> SupExpr (ELam ModeP TMultMany a b)
supELam Refl Refl = Refl

supELamR :: foreach (v :: RetVis) -> SupTy a -> SupExpr b -> SupExpr (ELamR ModeP v TMultMany a b)
supELamR v Refl Refl = case supRetVis v of Refl -> Refl

supEApp :: SupExpr f -> SupExpr a -> SupExpr (EApp f a)
supEApp Refl Refl = Refl

supETLam :: SupKind k -> SupExpr b -> SupExpr (ETLam ModeP k b)
supETLam Refl Refl = Refl

supETApp :: SupExpr e -> SupTy t -> SupExpr (ETApp e t)
supETApp Refl Refl = Refl

supECoLam :: SupTy t1 -> SupTy t2 -> SupExpr b -> SupExpr (ECoLam t1 t2 b)
supECoLam Refl Refl Refl = Refl

supECoLamR :: SupTy t1 -> SupTy t2 -> SupExpr b -> SupExpr (ECoLamR t1 t2 b)
supECoLamR Refl Refl Refl = Refl

supECoApp :: SupExpr e -> SupCo c -> SupExpr (ECoApp e c)
supECoApp Refl Refl = Refl

supECoAppR :: SupExpr e -> SupRCo r -> SupExpr (ECoAppR e r)
supECoAppR Refl Refl = Refl

supECast :: SupExpr e -> SupCo c -> SupExpr (ECast e c)
supECast Refl Refl = Refl

supECastR :: SupExpr e -> SupRCo r -> SupExpr (ECastR e r)
supECastR Refl Refl = Refl

supECon :: foreach (d :: Nat) (i :: Nat) (ord :: List SlotTag) -> SupTys ts -> SupTys xs -> SupRArgs kos -> SupExprs es -> SupExpr (ECon d i ts ord xs kos es)
supECon d i ord Refl Refl Refl Refl = case supNat d of Refl -> case supNat i of Refl -> case supSlotTags ord of Refl -> Refl

supECase :: SupExpr e -> SupTy r -> SupExprs alts -> SupExpr (ECase TMultMany e r alts)
supECase Refl Refl Refl = Refl

supECaseMatch :: SupExpr e -> SupTy r -> SupExpr m -> SupExpr u -> SupExpr (ECaseMatch e r m u)
supECaseMatch Refl Refl Refl Refl = Refl

supECaseR :: SupTy i -> SupExpr e -> SupCo c -> SupTy r -> SupExprs alts -> SupExpr (ECaseR TMultMany i e c r alts)
supECaseR Refl Refl Refl Refl Refl = Refl

supELet :: SupTy a -> SupExpr e -> SupExpr b -> SupExpr (ELet TMultMany a e b)
supELet Refl Refl Refl = Refl

supEFix :: SupTy a -> SupExpr e -> SupExpr (EFix a e)
supEFix Refl Refl = Refl

supETy :: SupTy t -> SupExpr (ETy t)
supETy Refl = Refl

supEAbsurd :: SupTy r -> SupCo c -> SupExpr (EAbsurd r c)
supEAbsurd Refl Refl = Refl

supExprsNil :: SupExprs []
supExprsNil = Refl

supExprsCons :: SupExpr e -> SupExprs es -> SupExprs (e : es)
supExprsCons Refl Refl = Refl

supRepl :: SupTy t -> SupRArg k -> SupExpr e -> SupRepl ('Repl t k e)
supRepl Refl Refl Refl = Refl

supArgTy :: SupTy t -> SupArg (ArgTy t)
supArgTy Refl = Refl

supArgCo :: SupCo c -> SupArg (ArgCo c)
supArgCo Refl = Refl

supArgsNil :: SupArgs []
supArgsNil = Refl

supArgsCons :: SupArg a -> SupArgs as -> SupArgs (a : as)
supArgsCons Refl Refl = Refl

supEType :: SupKind k -> SupEntry (EType k)
supEType Refl = Refl

supETerm :: SupTy a -> SupEntry (ETerm a)
supETerm Refl = Refl

supERet :: SupTy a -> SupEntry (ERet a)
supERet Refl = Refl

supECoer :: SupTy t1 -> SupTy t2 -> SupEntry (ECoer t1 t2)
supECoer Refl Refl = Refl

supECoerR :: SupTy t1 -> SupTy t2 -> SupEntry (ECoerR t1 t2)
supECoerR Refl Refl = Refl

supETypeR :: SupTy a -> SupEntry (ETypeR a)
supETypeR Refl = Refl

supCtxNil :: SupCtx []
supCtxNil = Refl

supCtxCons :: SupEntry en -> SupCtx g -> SupCtx (en : g)
supCtxCons Refl Refl = Refl

supSEx :: SupKind k -> SupSlot (SEx k)
supSEx Refl = Refl

supSEq :: SupTy l -> SupTy r -> SupSlot (SEq (MkEqn l r))
supSEq Refl Refl = Refl

supSEqR :: SupTy l -> SupTy r -> SupSlot (SEqR (MkEqn l r))
supSEqR Refl Refl = Refl

supSField :: foreach (b :: Bool) -> SupTy f -> SupSlot (SField (fieldMultOfBool b) f)
supSField False Refl = Refl
supSField True Refl = Refl

supSlotsNil :: SupSlots []
supSlotsNil = Refl

supSlotsCons :: SupSlot s -> SupSlots ss -> SupSlots (s : ss)
supSlotsCons Refl Refl = Refl

supMkCon :: SupSlots slots -> SupCon (MkCon slots)
supMkCon Refl = Refl

supConsNil :: SupCons []
supConsNil = Refl

supConsCons :: SupCon c -> SupCons cs -> SupCons (c : cs)
supConsCons Refl Refl = Refl

supMkDecl :: SupKinds ks -> SupCons cs -> SupDecl (MkDecl ks cs)
supMkDecl Refl Refl = Refl

supMkNewDecl :: SupKinds ks -> SupTy rep -> SupDecl (MkNewDecl ks rep)
supMkNewDecl Refl Refl = Refl

type MatchableTy = TTm (EMatch Matchable)
type UnmatchableTy = TTm (EMatch Unmatchable)
type UnitBodyTy = TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))

supMatchableTy :: SupTy MatchableTy
supMatchableTy = Refl

supUnmatchableTy :: SupTy UnmatchableTy
supUnmatchableTy = Refl

supUnitBody :: SupTy UnitBodyTy
supUnitBody = Refl

supLowerRepl :: SupRepl ('Repl UnitBodyTy (RANom (CoRefl UnitBodyTy)) (ETy UnitBodyTy))
supLowerRepl = Refl

--------------------------------------------------------------------------------
-- Left-inverse soundness: decodeX (encodeX x) :~: Just y -> x :~: y
--------------------------------------------------------------------------------

data IsMaybe (m :: Maybe a) where
    IsNothing :: m :~: Nothing -> IsMaybe m
    IsJust :: foreach (x :: a) -> m :~: Just x -> IsMaybe m

isMaybe :: foreach (m :: Maybe a) -> IsMaybe m
isMaybe Nothing = IsNothing Refl
isMaybe (Just x) = IsJust x Refl

type UnsupObj = LOCon (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

-- | Case split on whether 'encodeFieldMult' accepts 'TMultMany', 'TMultOne', or rejects with 'UnsupObj'.
data FieldMultView (mp :: Ty) (fObj :: LFObj) where
    FMVMany :: mp :~: TMultMany -> FieldMultView mp fObj
    FMVOne :: mp :~: TMultOne -> FieldMultView mp fObj
    FMVUnsup :: encodeFieldMult mp fObj :~: UnsupObj -> FieldMultView mp fObj

viewFieldMult :: foreach (mp :: Ty) (fObj :: LFObj) -> FieldMultView mp fObj
viewFieldMult TMultMany _ = FMVMany Refl
viewFieldMult TMultOne _ = FMVOne Refl
viewFieldMult (TVar _) _ = FMVUnsup Refl
viewFieldMult TMatchability _ = FMVUnsup Refl
viewFieldMult TMultiplicity _ = FMVUnsup Refl
viewFieldMult (TMultMul _ _) _ = FMVUnsup Refl
viewFieldMult (TArr _ _ _ _ _) _ = FMVUnsup Refl
viewFieldMult (TAll _ _ _ _) _ = FMVUnsup Refl
viewFieldMult (TExists _ _ _) _ = FMVUnsup Refl
viewFieldMult (TPi _ _ _ _ _) _ = FMVUnsup Refl
viewFieldMult (TCoArr _ _ _) _ = FMVUnsup Refl
viewFieldMult (TCoArrR _ _ _) _ = FMVUnsup Refl
viewFieldMult (TCon _) _ = FMVUnsup Refl
viewFieldMult (TFam _ _) _ = FMVUnsup Refl
viewFieldMult (THidden _) _ = FMVUnsup Refl
viewFieldMult (TPrim _) _ = FMVUnsup Refl
viewFieldMult (TSolo _) _ = FMVUnsup Refl
viewFieldMult (TApp _ _) _ = FMVUnsup Refl
viewFieldMult (TCast _ _) _ = FMVUnsup Refl
viewFieldMult (TCApp _ _) _ = FMVUnsup Refl
viewFieldMult (TPro _ _ _ _) _ = FMVUnsup Refl
viewFieldMult (TTm _) _ = FMVUnsup Refl
viewFieldMult TSize _ = FMVUnsup Refl
viewFieldMult TExtSize _ = FMVUnsup Refl
viewFieldMult TSize0 _ = FMVUnsup Refl
viewFieldMult (TSizeUp _) _ = FMVUnsup Refl
viewFieldMult (TSizeMax _ _) _ = FMVUnsup Refl
viewFieldMult (TSizeFin _) _ = FMVUnsup Refl
viewFieldMult TSizeInfty _ = FMVUnsup Refl
viewFieldMult (TSizeLt _ _ _) _ = FMVUnsup Refl
viewFieldMult (TSizeLe _ _ _) _ = FMVUnsup Refl
viewFieldMult (TSizeSub _ _) _ = FMVUnsup Refl
viewFieldMult (TDelayed _ _ _) _ = FMVUnsup Refl
viewFieldMult (TSizeArr _ _) _ = FMVUnsup Refl

-- | Case split on whether 'ifMultMany' returns @ok@ or 'UnsupObj'.
data MultManyView (mp :: Ty) (ok :: LFObj) where
    MMVMany :: mp :~: TMultMany -> MultManyView mp ok
    MMVUnsup :: ifMultMany mp ok :~: UnsupObj -> MultManyView mp ok

viewMultMany :: foreach (mp :: Ty) (ok :: LFObj) -> MultManyView mp ok
viewMultMany TMultMany _ = MMVMany Refl
viewMultMany (TVar _) _ = MMVUnsup Refl
viewMultMany TMatchability _ = MMVUnsup Refl
viewMultMany TMultiplicity _ = MMVUnsup Refl
viewMultMany TMultOne _ = MMVUnsup Refl
viewMultMany (TMultMul _ _) _ = MMVUnsup Refl
viewMultMany (TArr _ _ _ _ _) _ = MMVUnsup Refl
viewMultMany (TAll _ _ _ _) _ = MMVUnsup Refl
viewMultMany (TExists _ _ _) _ = MMVUnsup Refl
viewMultMany (TPi _ _ _ _ _) _ = MMVUnsup Refl
viewMultMany (TCoArr _ _ _) _ = MMVUnsup Refl
viewMultMany (TCoArrR _ _ _) _ = MMVUnsup Refl
viewMultMany (TCon _) _ = MMVUnsup Refl
viewMultMany (TFam _ _) _ = MMVUnsup Refl
viewMultMany (THidden _) _ = MMVUnsup Refl
viewMultMany (TPrim _) _ = MMVUnsup Refl
viewMultMany (TSolo _) _ = MMVUnsup Refl
viewMultMany (TApp _ _) _ = MMVUnsup Refl
viewMultMany (TCast _ _) _ = MMVUnsup Refl
viewMultMany (TCApp _ _) _ = MMVUnsup Refl
viewMultMany (TPro _ _ _ _) _ = MMVUnsup Refl
viewMultMany (TTm _) _ = MMVUnsup Refl
viewMultMany TSize _ = MMVUnsup Refl
viewMultMany TExtSize _ = MMVUnsup Refl
viewMultMany TSize0 _ = MMVUnsup Refl
viewMultMany (TSizeUp _) _ = MMVUnsup Refl
viewMultMany (TSizeMax _ _) _ = MMVUnsup Refl
viewMultMany (TSizeFin _) _ = MMVUnsup Refl
viewMultMany TSizeInfty _ = MMVUnsup Refl
viewMultMany (TSizeLt _ _ _) _ = MMVUnsup Refl
viewMultMany (TSizeLe _ _ _) _ = MMVUnsup Refl
viewMultMany (TSizeSub _ _) _ = MMVUnsup Refl
viewMultMany (TDelayed _ _ _) _ = MMVUnsup Refl
viewMultMany (TSizeArr _ _) _ = MMVUnsup Refl

-- | Case split on whether 'ifCoReflMultMany' returns @ok@ or 'UnsupObj'.
data CoReflMultManyView (cpi :: Co) (ok :: LFObj) where
    CRMMVMany :: cpi :~: CoRefl TMultMany -> CoReflMultManyView cpi ok
    CRMMVUnsup :: ifCoReflMultMany cpi ok :~: UnsupObj -> CoReflMultManyView cpi ok

viewCoReflMultMany :: foreach (cpi :: Co) (ok :: LFObj) -> CoReflMultManyView cpi ok
viewCoReflMultMany (CoRefl mp) ok = case viewMultMany mp ok of
    MMVMany Refl -> CRMMVMany Refl
    MMVUnsup eqU -> CRMMVUnsup eqU
viewCoReflMultMany (CoVar _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSym _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoTrans _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCon _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoFamily _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoFamilyCong _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoApp _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCApp _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoAppL _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoAppR _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoPro _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoStep _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoFunExt _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoNth _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCall _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCase _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCaseR _ _ _ _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoFieldR _ _ _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCoArrL _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCoArrR _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoKindDom _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoMultMul _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSelMult _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSelMultR _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoArr _ _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoAll _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoAllD _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoExists _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoPi _ _ _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoPiD _ _ _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCoArr _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoPiDom _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoDom _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCod _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoInst _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoInstR _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCoInst _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoGRefl _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoGReflFun _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoLam _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoLamR _ _ _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoTLam _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoCoLam _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoFix _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoLet _ _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoAbsurd _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeUp _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeUpDom _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeMax _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeFin _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeFinDom _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeLt _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeLe _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeOrdL _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeOrdR _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeSub _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeSubL _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeSubR _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoDelayed _ _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoDelayedSize _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoDelayedFn _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeArr _ _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeArrDom _) _ = CRMMVUnsup Refl
viewCoReflMultMany (CoSizeArrCod _) _ = CRMMVUnsup Refl

-- | Left-inverse theorems (1 line per unsupported ctor, linear per supported ctor).
decodeEncodeKindOnly :: foreach (k :: Kind) (k' :: Kind) -> decodeKind (encodeKind k) :~: Just k' -> k :~: k'
decodeEncodeKindOnly KType _ eq = justInj eq
decodeEncodeKindOnly (KUnboxed _) _ eq = case eq of {}
decodeEncodeKindOnly (KCoFun _ _ _) _ eq = case eq of {}
decodeEncodeKindOnly (KTy a) _ eq =
    case isMaybe (decodeTy (encodeTy a)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust a1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeTyOnly a a1 eq1 of Refl -> Refl
decodeEncodeKindOnly (KFun m k1 k2) _ eq =
    case isMaybe (decodeTy (encodeTy m)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust m1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeKind (encodeKind k1)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust k1p eq2 -> case eq2 of
                        Refl ->
                            case isMaybe (decodeKind (encodeKind k2)) of
                                IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                IsJust k2p eq3 -> case eq3 of
                                    Refl ->
                                        case justInj eq of
                                            Refl ->
                                                case decodeEncodeTyOnly m m1 eq1 of
                                                    Refl ->
                                                        case decodeEncodeKindOnly k1 k1p eq2 of
                                                            Refl ->
                                                                case decodeEncodeKindOnly k2 k2p eq3 of Refl -> Refl

decodeEncodeKindsOnly :: foreach (ks :: List Kind) (ks' :: List Kind) -> decodeKinds (encodeKinds ks) :~: Just ks' -> ks :~: ks'
decodeEncodeKindsOnly [] _ eq = justInj eq
decodeEncodeKindsOnly (k : ks) _ eq =
    case isMaybe (decodeKind (encodeKind k)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust kp eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeKinds (encodeKinds ks)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust ksp eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeKindOnly k kp eq1 of
                                        Refl ->
                                            case decodeEncodeKindsOnly ks ksp eq2 of Refl -> Refl

decodeEncodeTyOnly :: foreach (t :: Ty) (t' :: Ty) -> decodeTy (encodeTy t) :~: Just t' -> t :~: t'
decodeEncodeTyOnly (TVar x) _ eq = case supNat x of Refl -> justInj eq
decodeEncodeTyOnly TMatchability _ eq = justInj eq
decodeEncodeTyOnly (TArr ModeL _ _ _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TArr ModeP mf mp a b) _ eq =
    case viewMultMany mp (loApp3 STArr (encodeTy mf) (encodeTy a) (encodeTy b)) of
        MMVUnsup eqU -> case eqU of Refl -> case eq of {}
        MMVMany Refl ->
            case isMaybe (decodeTy (encodeTy mf)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust mf1 eq1 -> case eq1 of
                    Refl ->
                        case isMaybe (decodeTy (encodeTy a)) of
                            IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                            IsJust a1 eq2 -> case eq2 of
                                Refl ->
                                    case isMaybe (decodeTy (encodeTy b)) of
                                        IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                        IsJust b1 eq3 -> case eq3 of
                                            Refl ->
                                                case justInj eq of
                                                    Refl ->
                                                        case decodeEncodeTyOnly mf mf1 eq1 of
                                                            Refl ->
                                                                case decodeEncodeTyOnly a a1 eq2 of
                                                                    Refl ->
                                                                        case decodeEncodeTyOnly b b1 eq3 of Refl -> Refl
decodeEncodeTyOnly (TAll ModeL _ _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TAll ModeP mf k b) _ eq =
    case isMaybe (decodeTy (encodeTy mf)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust mf1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeKind (encodeKind k)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust k1 eq2 -> case eq2 of
                        Refl ->
                            case isMaybe (decodeTy (encodeTy b)) of
                                IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                IsJust b1 eq3 -> case eq3 of
                                    Refl ->
                                        case justInj eq of
                                            Refl ->
                                                case decodeEncodeTyOnly mf mf1 eq1 of
                                                    Refl ->
                                                        case decodeEncodeKindOnly k k1 eq2 of
                                                            Refl ->
                                                                case decodeEncodeTyOnly b b1 eq3 of Refl -> Refl
decodeEncodeTyOnly (TPi ModeL _ _ _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TPi ModeP vis mp a b) _ eq =
    case viewMultMany mp (loApp3 STPi (encodeRetVis vis) (encodeTy a) (encodeTy b)) of
        MMVUnsup eqU -> case eqU of Refl -> case eq of {}
        MMVMany Refl ->
            case supRetVis vis of
                Refl ->
                    case isMaybe (decodeTy (encodeTy a)) of
                        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                        IsJust a1 eq1 -> case eq1 of
                            Refl ->
                                case isMaybe (decodeTy (encodeTy b)) of
                                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                                    IsJust b1 eq2 -> case eq2 of
                                        Refl ->
                                            case justInj eq of
                                                Refl ->
                                                    case decodeEncodeTyOnly a a1 eq1 of
                                                        Refl ->
                                                            case decodeEncodeTyOnly b b1 eq2 of Refl -> Refl
decodeEncodeTyOnly (TCoArr t1 t2 b) _ eq =
    case isMaybe (decodeTy (encodeTy t1)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust u1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy t2)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust u2 eq2 -> case eq2 of
                        Refl ->
                            case isMaybe (decodeTy (encodeTy b)) of
                                IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                IsJust b1 eq3 -> case eq3 of
                                    Refl ->
                                        case justInj eq of
                                            Refl ->
                                                case decodeEncodeTyOnly t1 u1 eq1 of
                                                    Refl ->
                                                        case decodeEncodeTyOnly t2 u2 eq2 of
                                                            Refl ->
                                                                case decodeEncodeTyOnly b b1 eq3 of Refl -> Refl
decodeEncodeTyOnly (TCoArrR t1 t2 b) _ eq =
    case isMaybe (decodeTy (encodeTy t1)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust u1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy t2)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust u2 eq2 -> case eq2 of
                        Refl ->
                            case isMaybe (decodeTy (encodeTy b)) of
                                IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                IsJust b1 eq3 -> case eq3 of
                                    Refl ->
                                        case justInj eq of
                                            Refl ->
                                                case decodeEncodeTyOnly t1 u1 eq1 of
                                                    Refl ->
                                                        case decodeEncodeTyOnly t2 u2 eq2 of
                                                            Refl ->
                                                                case decodeEncodeTyOnly b b1 eq3 of Refl -> Refl
decodeEncodeTyOnly (TCon d) _ eq = case supNat d of Refl -> justInj eq
decodeEncodeTyOnly (TApp f a) _ eq =
    case isMaybe (decodeTy (encodeTy f)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust f1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy a)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust a1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeTyOnly f f1 eq1 of
                                        Refl ->
                                            case decodeEncodeTyOnly a a1 eq2 of Refl -> Refl
decodeEncodeTyOnly (TPro d i ts fs) _ eq =
    case supNat d of
        Refl ->
            case supNat i of
                Refl ->
                    case isMaybe (decodeTys (encodeTys ts)) of
                        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                        IsJust ts1 eq1 -> case eq1 of
                            Refl ->
                                case isMaybe (decodeTys (encodeTys fs)) of
                                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                                    IsJust fs1 eq2 -> case eq2 of
                                        Refl ->
                                            case justInj eq of
                                                Refl ->
                                                    case decodeEncodeTysOnly ts ts1 eq1 of
                                                        Refl ->
                                                            case decodeEncodeTysOnly fs fs1 eq2 of Refl -> Refl
decodeEncodeTyOnly (TTm e) _ eq =
    case isMaybe (decodeExpr (encodeExpr e)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust e1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeExprOnly e e1 eq1 of Refl -> Refl
decodeEncodeTyOnly TMultiplicity _ eq = case eq of {}
decodeEncodeTyOnly TMultOne _ eq = case eq of {}
decodeEncodeTyOnly TMultMany _ eq = case eq of {}
decodeEncodeTyOnly (TMultMul _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TExists _ _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TFam _ _) _ eq = case eq of {}
decodeEncodeTyOnly (THidden _) _ eq = case eq of {}
decodeEncodeTyOnly (TPrim _) _ eq = case eq of {}
decodeEncodeTyOnly (TSolo _) _ eq = case eq of {}
decodeEncodeTyOnly (TCast _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TCApp _ _) _ eq = case eq of {}
decodeEncodeTyOnly TSize _ eq = case eq of {}
decodeEncodeTyOnly TExtSize _ eq = case eq of {}
decodeEncodeTyOnly TSize0 _ eq = case eq of {}
decodeEncodeTyOnly (TSizeUp _) _ eq = case eq of {}
decodeEncodeTyOnly (TSizeMax _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TSizeFin _) _ eq = case eq of {}
decodeEncodeTyOnly TSizeInfty _ eq = case eq of {}
decodeEncodeTyOnly (TSizeLt _ _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TSizeLe _ _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TSizeSub _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TDelayed _ _ _) _ eq = case eq of {}
decodeEncodeTyOnly (TSizeArr _ _) _ eq = case eq of {}

decodeEncodeTysOnly :: foreach (ts :: List Ty) (ts' :: List Ty) -> decodeTys (encodeTys ts) :~: Just ts' -> ts :~: ts'
decodeEncodeTysOnly [] _ eq = justInj eq
decodeEncodeTysOnly (t : ts) _ eq =
    case isMaybe (decodeTy (encodeTy t)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust t1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTys (encodeTys ts)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust ts1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeTyOnly t t1 eq1 of
                                        Refl ->
                                            case decodeEncodeTysOnly ts ts1 eq2 of Refl -> Refl

decodeEncodeCoOnly :: foreach (c :: Co) (c' :: Co) -> decodeCo (encodeCo c) :~: Just c' -> c :~: c'
decodeEncodeCoOnly (CoVar x) _ eq = case supNat x of Refl -> justInj eq
decodeEncodeCoOnly (CoRefl t) _ eq =
    case isMaybe (decodeTy (encodeTy t)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust t1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeTyOnly t t1 eq1 of Refl -> Refl
decodeEncodeCoOnly (CoSym c) _ eq =
    case isMaybe (decodeCo (encodeCo c)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust c1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeCoOnly c c1 eq1 of Refl -> Refl
decodeEncodeCoOnly (CoTrans c1 c2) _ eq =
    case isMaybe (decodeCo (encodeCo c1)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust a1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeCo (encodeCo c2)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust a2 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeCoOnly c1 a1 eq1 of
                                        Refl ->
                                            case decodeEncodeCoOnly c2 a2 eq2 of Refl -> Refl
decodeEncodeCoOnly (CoCon d cs) _ eq =
    case supNat d of
        Refl ->
            case isMaybe (decodeCos (encodeCos cs)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust cs1 eq1 -> case eq1 of
                    Refl ->
                        case justInj eq of
                            Refl ->
                                case decodeEncodeCosOnly cs cs1 eq1 of Refl -> Refl
decodeEncodeCoOnly (CoApp c1 c2) _ eq =
    case isMaybe (decodeCo (encodeCo c1)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust a1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeCo (encodeCo c2)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust a2 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeCoOnly c1 a1 eq1 of
                                        Refl ->
                                            case decodeEncodeCoOnly c2 a2 eq2 of Refl -> Refl
decodeEncodeCoOnly (CoPro d i ts cs) _ eq =
    case supNat d of
        Refl ->
            case supNat i of
                Refl ->
                    case isMaybe (decodeTys (encodeTys ts)) of
                        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                        IsJust ts1 eq1 -> case eq1 of
                            Refl ->
                                case isMaybe (decodeCos (encodeCos cs)) of
                                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                                    IsJust cs1 eq2 -> case eq2 of
                                        Refl ->
                                            case justInj eq of
                                                Refl ->
                                                    case decodeEncodeTysOnly ts ts1 eq1 of
                                                        Refl ->
                                                            case decodeEncodeCosOnly cs cs1 eq2 of Refl -> Refl
decodeEncodeCoOnly (CoNth k c) _ eq =
    case supNat k of
        Refl ->
            case isMaybe (decodeCo (encodeCo c)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust c1 eq1 -> case eq1 of
                    Refl ->
                        case justInj eq of
                            Refl ->
                                case decodeEncodeCoOnly c c1 eq1 of Refl -> Refl
decodeEncodeCoOnly (CoArr ModeL _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoArr ModeP mf cpi c1 c2) _ eq =
    case viewCoReflMultMany cpi (loApp3 SCoArr (encodeTy mf) (encodeCo c1) (encodeCo c2)) of
        CRMMVUnsup eqU -> case eqU of Refl -> case eq of {}
        CRMMVMany Refl ->
            case isMaybe (decodeTy (encodeTy mf)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust mf1 eq1 -> case eq1 of
                    Refl ->
                        case isMaybe (decodeCo (encodeCo c1)) of
                            IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                            IsJust a1 eq2 -> case eq2 of
                                Refl ->
                                    case isMaybe (decodeCo (encodeCo c2)) of
                                        IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                        IsJust a2 eq3 -> case eq3 of
                                            Refl ->
                                                case justInj eq of
                                                    Refl ->
                                                        case decodeEncodeTyOnly mf mf1 eq1 of
                                                            Refl ->
                                                                case decodeEncodeCoOnly c1 a1 eq2 of
                                                                    Refl ->
                                                                        case decodeEncodeCoOnly c2 a2 eq3 of Refl -> Refl
decodeEncodeCoOnly (CoAll ModeL _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoAll ModeP mf k c) _ eq =
    case isMaybe (decodeTy (encodeTy mf)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust mf1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeKind (encodeKind k)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust k1 eq2 -> case eq2 of
                        Refl ->
                            case isMaybe (decodeCo (encodeCo c)) of
                                IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                IsJust c1 eq3 -> case eq3 of
                                    Refl ->
                                        case justInj eq of
                                            Refl ->
                                                case decodeEncodeTyOnly mf mf1 eq1 of
                                                    Refl ->
                                                        case decodeEncodeKindOnly k k1 eq2 of
                                                            Refl ->
                                                                case decodeEncodeCoOnly c c1 eq3 of Refl -> Refl
decodeEncodeCoOnly (CoFamily _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoFamilyCong _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoCApp _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoAppL _) _ eq = case eq of {}
decodeEncodeCoOnly (CoAppR _) _ eq = case eq of {}
decodeEncodeCoOnly (CoStep _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoFunExt _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoCall _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoCase _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoCaseR _ _ _ _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoFieldR _ _ _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoCoArrL _) _ eq = case eq of {}
decodeEncodeCoOnly (CoCoArrR _) _ eq = case eq of {}
decodeEncodeCoOnly (CoKindDom _) _ eq = case eq of {}
decodeEncodeCoOnly (CoMultMul _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSelMult _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSelMultR _) _ eq = case eq of {}
decodeEncodeCoOnly (CoAllD _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoExists _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoPi _ _ _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoPiD _ _ _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoCoArr _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoPiDom _) _ eq = case eq of {}
decodeEncodeCoOnly (CoDom _) _ eq = case eq of {}
decodeEncodeCoOnly (CoCod _) _ eq = case eq of {}
decodeEncodeCoOnly (CoInst _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoInstR _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoCoInst _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoGRefl _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoGReflFun _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoLam _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoLamR _ _ _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoTLam _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoCoLam _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoFix _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoLet _ _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoAbsurd _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeUp _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeUpDom _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeMax _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeFin _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeFinDom _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeLt _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeLe _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeOrdL _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeOrdR _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeSub _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeSubL _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeSubR _) _ eq = case eq of {}
decodeEncodeCoOnly (CoDelayed _ _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoDelayedSize _) _ eq = case eq of {}
decodeEncodeCoOnly (CoDelayedFn _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeArr _ _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeArrDom _) _ eq = case eq of {}
decodeEncodeCoOnly (CoSizeArrCod _) _ eq = case eq of {}

decodeEncodeCosOnly :: foreach (cs :: List Co) (cs' :: List Co) -> decodeCos (encodeCos cs) :~: Just cs' -> cs :~: cs'
decodeEncodeCosOnly [] _ eq = justInj eq
decodeEncodeCosOnly (c : cs) _ eq =
    case isMaybe (decodeCo (encodeCo c)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust c1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeCos (encodeCos cs)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust cs1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeCoOnly c c1 eq1 of
                                        Refl ->
                                            case decodeEncodeCosOnly cs cs1 eq2 of Refl -> Refl

decodeEncodeRCoOnly :: foreach (r :: RCo) (r' :: RCo) -> decodeRCo (encodeRCo r) :~: Just r' -> r :~: r'
decodeEncodeRCoOnly (RCoVar x) _ eq = case supNat x of Refl -> justInj eq
decodeEncodeRCoOnly (RCoRefl t) _ eq =
    case isMaybe (decodeTy (encodeTy t)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust t1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeTyOnly t t1 eq1 of Refl -> Refl
decodeEncodeRCoOnly (RCoSym r) _ eq =
    case isMaybe (decodeRCo (encodeRCo r)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust r1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeRCoOnly r r1 eq1 of Refl -> Refl
decodeEncodeRCoOnly (RCoTrans r1 r2) _ eq =
    case isMaybe (decodeRCo (encodeRCo r1)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust a1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeRCo (encodeRCo r2)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust a2 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeRCoOnly r1 a1 eq1 of
                                        Refl ->
                                            case decodeEncodeRCoOnly r2 a2 eq2 of Refl -> Refl
decodeEncodeRCoOnly (RCoSub c) _ eq =
    case isMaybe (decodeCo (encodeCo c)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust c1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeCoOnly c c1 eq1 of Refl -> Refl
decodeEncodeRCoOnly (RCoNew d ts) _ eq =
    case supNat d of
        Refl ->
            case isMaybe (decodeTys (encodeTys ts)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust ts1 eq1 -> case eq1 of
                    Refl ->
                        case justInj eq of
                            Refl ->
                                case decodeEncodeTysOnly ts ts1 eq1 of Refl -> Refl
decodeEncodeRCoOnly (RCoArr ModeL _ _ _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoArr ModeP mf cpi r1 r2) _ eq =
    case viewCoReflMultMany cpi (loApp3 SRCoArr (encodeTy mf) (encodeRCo r1) (encodeRCo r2)) of
        CRMMVUnsup eqU -> case eqU of Refl -> case eq of {}
        CRMMVMany Refl ->
            case isMaybe (decodeTy (encodeTy mf)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust mf1 eq1 -> case eq1 of
                    Refl ->
                        case isMaybe (decodeRCo (encodeRCo r1)) of
                            IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                            IsJust a1 eq2 -> case eq2 of
                                Refl ->
                                    case isMaybe (decodeRCo (encodeRCo r2)) of
                                        IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                        IsJust a2 eq3 -> case eq3 of
                                            Refl ->
                                                case justInj eq of
                                                    Refl ->
                                                        case decodeEncodeTyOnly mf mf1 eq1 of
                                                            Refl ->
                                                                case decodeEncodeRCoOnly r1 a1 eq2 of
                                                                    Refl ->
                                                                        case decodeEncodeRCoOnly r2 a2 eq3 of Refl -> Refl
decodeEncodeRCoOnly (RCoAll ModeL _ _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoAll ModeP mf k r) _ eq =
    case isMaybe (decodeTy (encodeTy mf)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust mf1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeKind (encodeKind k)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust k1 eq2 -> case eq2 of
                        Refl ->
                            case isMaybe (decodeRCo (encodeRCo r)) of
                                IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                IsJust r1 eq3 -> case eq3 of
                                    Refl ->
                                        case justInj eq of
                                            Refl ->
                                                case decodeEncodeTyOnly mf mf1 eq1 of
                                                    Refl ->
                                                        case decodeEncodeKindOnly k k1 eq2 of
                                                            Refl ->
                                                                case decodeEncodeRCoOnly r r1 eq3 of Refl -> Refl
decodeEncodeRCoOnly (RCoPackPush _ _ _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoReplay _ _ _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoAllD _ _ _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoExists _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoPi _ _ _ _ _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoPiD _ _ _ _ _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoCon _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoApp _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoDom _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoCod _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoInst _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoInstK _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoInstArr _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoPiDom _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoFunDom _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoFunInst _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoInstR _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoCoInst _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoRCoArrL _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoRCoArrR _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoRCoInst _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoField _ _ _ _ _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoSizeArr _ _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoSoloField _) _ eq = case eq of {}
decodeEncodeRCoOnly (RCoSizeArrCod _) _ eq = case eq of {}

decodeEncodeRArgOnly :: foreach (a :: RArg) (a' :: RArg) -> decodeRArg (encodeRArg a) :~: Just a' -> a :~: a'
decodeEncodeRArgOnly (RANom c) _ eq =
    case isMaybe (decodeCo (encodeCo c)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust c1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeCoOnly c c1 eq1 of Refl -> Refl
decodeEncodeRArgOnly (RARep r) _ eq =
    case isMaybe (decodeRCo (encodeRCo r)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust r1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeRCoOnly r r1 eq1 of Refl -> Refl
decodeEncodeRArgOnly (RAPhant t1 t2) _ eq =
    case isMaybe (decodeTy (encodeTy t1)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust u1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy t2)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust u2 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeTyOnly t1 u1 eq1 of
                                        Refl ->
                                            case decodeEncodeTyOnly t2 u2 eq2 of Refl -> Refl
decodeEncodeRArgOnly (RASizeOrd _) _ eq = case eq of {}
decodeEncodeRArgOnly (RASizeSub _) _ eq = case eq of {}

decodeEncodeRArgsOnly :: foreach (as :: List RArg) (as' :: List RArg) -> decodeRArgs (encodeRArgs as) :~: Just as' -> as :~: as'
decodeEncodeRArgsOnly [] _ eq = justInj eq
decodeEncodeRArgsOnly (a : as) _ eq =
    case isMaybe (decodeRArg (encodeRArg a)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust a1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeRArgs (encodeRArgs as)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust as1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeRArgOnly a a1 eq1 of
                                        Refl ->
                                            case decodeEncodeRArgsOnly as as1 eq2 of Refl -> Refl

decodeEncodeExprOnly :: foreach (e :: Expr) (e' :: Expr) -> decodeExpr (encodeExpr e) :~: Just e' -> e :~: e'
decodeEncodeExprOnly (EVar x) _ eq = case supNat x of Refl -> justInj eq
decodeEncodeExprOnly (EMatch m) _ eq = case supMatchFlag m of Refl -> justInj eq
decodeEncodeExprOnly (ELam ModeL _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ELam ModeP mp a b) _ eq =
    case viewMultMany mp (loApp2 SELam (encodeTy a) (encodeExpr b)) of
        MMVUnsup eqU -> case eqU of Refl -> case eq of {}
        MMVMany Refl ->
            case isMaybe (decodeTy (encodeTy a)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust a1 eq1 -> case eq1 of
                    Refl ->
                        case isMaybe (decodeExpr (encodeExpr b)) of
                            IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                            IsJust b1 eq2 -> case eq2 of
                                Refl ->
                                    case justInj eq of
                                        Refl ->
                                            case decodeEncodeTyOnly a a1 eq1 of
                                                Refl ->
                                                    case decodeEncodeExprOnly b b1 eq2 of Refl -> Refl
decodeEncodeExprOnly (ELamR ModeL _ _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ELamR ModeP vis mp a b) _ eq =
    case viewMultMany mp (loApp3 SELamR (encodeRetVis vis) (encodeTy a) (encodeExpr b)) of
        MMVUnsup eqU -> case eqU of Refl -> case eq of {}
        MMVMany Refl ->
            case supRetVis vis of
                Refl ->
                    case isMaybe (decodeTy (encodeTy a)) of
                        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                        IsJust a1 eq1 -> case eq1 of
                            Refl ->
                                case isMaybe (decodeExpr (encodeExpr b)) of
                                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                                    IsJust b1 eq2 -> case eq2 of
                                        Refl ->
                                            case justInj eq of
                                                Refl ->
                                                    case decodeEncodeTyOnly a a1 eq1 of
                                                        Refl ->
                                                            case decodeEncodeExprOnly b b1 eq2 of Refl -> Refl
decodeEncodeExprOnly (EApp f a) _ eq =
    case isMaybe (decodeExpr (encodeExpr f)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust f1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeExpr (encodeExpr a)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust a1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeExprOnly f f1 eq1 of
                                        Refl ->
                                            case decodeEncodeExprOnly a a1 eq2 of Refl -> Refl
decodeEncodeExprOnly (ETLam ModeL _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ETLam ModeP k b) _ eq =
    case isMaybe (decodeKind (encodeKind k)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust k1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeExpr (encodeExpr b)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust b1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeKindOnly k k1 eq1 of
                                        Refl ->
                                            case decodeEncodeExprOnly b b1 eq2 of Refl -> Refl
decodeEncodeExprOnly (ETApp e t) _ eq =
    case isMaybe (decodeExpr (encodeExpr e)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust e1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy t)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust t1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeExprOnly e e1 eq1 of
                                        Refl ->
                                            case decodeEncodeTyOnly t t1 eq2 of Refl -> Refl
decodeEncodeExprOnly (ECoLam t1 t2 b) _ eq =
    case isMaybe (decodeTy (encodeTy t1)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust u1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy t2)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust u2 eq2 -> case eq2 of
                        Refl ->
                            case isMaybe (decodeExpr (encodeExpr b)) of
                                IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                IsJust b1 eq3 -> case eq3 of
                                    Refl ->
                                        case justInj eq of
                                            Refl ->
                                                case decodeEncodeTyOnly t1 u1 eq1 of
                                                    Refl ->
                                                        case decodeEncodeTyOnly t2 u2 eq2 of
                                                            Refl ->
                                                                case decodeEncodeExprOnly b b1 eq3 of Refl -> Refl
decodeEncodeExprOnly (ECoLamR t1 t2 b) _ eq =
    case isMaybe (decodeTy (encodeTy t1)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust u1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy t2)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust u2 eq2 -> case eq2 of
                        Refl ->
                            case isMaybe (decodeExpr (encodeExpr b)) of
                                IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                IsJust b1 eq3 -> case eq3 of
                                    Refl ->
                                        case justInj eq of
                                            Refl ->
                                                case decodeEncodeTyOnly t1 u1 eq1 of
                                                    Refl ->
                                                        case decodeEncodeTyOnly t2 u2 eq2 of
                                                            Refl ->
                                                                case decodeEncodeExprOnly b b1 eq3 of Refl -> Refl
decodeEncodeExprOnly (ECoApp e c) _ eq =
    case isMaybe (decodeExpr (encodeExpr e)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust e1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeCo (encodeCo c)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust c1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeExprOnly e e1 eq1 of
                                        Refl ->
                                            case decodeEncodeCoOnly c c1 eq2 of Refl -> Refl
decodeEncodeExprOnly (ECoAppR e r) _ eq =
    case isMaybe (decodeExpr (encodeExpr e)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust e1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeRCo (encodeRCo r)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust r1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeExprOnly e e1 eq1 of
                                        Refl ->
                                            case decodeEncodeRCoOnly r r1 eq2 of Refl -> Refl
decodeEncodeExprOnly (ECast e c) _ eq =
    case isMaybe (decodeExpr (encodeExpr e)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust e1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeCo (encodeCo c)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust c1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeExprOnly e e1 eq1 of
                                        Refl ->
                                            case decodeEncodeCoOnly c c1 eq2 of Refl -> Refl
decodeEncodeExprOnly (ECastR e r) _ eq =
    case isMaybe (decodeExpr (encodeExpr e)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust e1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeRCo (encodeRCo r)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust r1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeExprOnly e e1 eq1 of
                                        Refl ->
                                            case decodeEncodeRCoOnly r r1 eq2 of Refl -> Refl
decodeEncodeExprOnly (ECon d i ts ord xs kos es) _ eq =
    case supNat d of
        Refl ->
            case supNat i of
                Refl ->
                    case supSlotTags ord of
                        Refl ->
                            case isMaybe (decodeTys (encodeTys ts)) of
                                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                                IsJust ts1 eq1 -> case eq1 of
                                    Refl ->
                                        case isMaybe (decodeTys (encodeTys xs)) of
                                            IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                                            IsJust xs1 eq2 -> case eq2 of
                                                Refl ->
                                                    case isMaybe (decodeRArgs (encodeRArgs kos)) of
                                                        IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                                        IsJust kos1 eq3 -> case eq3 of
                                                            Refl ->
                                                                case isMaybe (decodeExprs (encodeExprs es)) of
                                                                    IsNothing eq4 -> case eq4 of Refl -> case eq of {}
                                                                    IsJust es1 eq4 -> case eq4 of
                                                                        Refl ->
                                                                            case justInj eq of
                                                                                Refl ->
                                                                                    case decodeEncodeTysOnly ts ts1 eq1 of
                                                                                        Refl ->
                                                                                            case decodeEncodeTysOnly xs xs1 eq2 of
                                                                                                Refl ->
                                                                                                    case decodeEncodeRArgsOnly kos kos1 eq3 of
                                                                                                        Refl ->
                                                                                                            case decodeEncodeExprsOnly es es1 eq4 of Refl -> Refl
decodeEncodeExprOnly (ECase q e r alts) _ eq =
    case viewMultMany q (loApp3 SECase (encodeExpr e) (encodeTy r) (encodeExprs alts)) of
        MMVUnsup eqU -> case eqU of Refl -> case eq of {}
        MMVMany Refl ->
            case isMaybe (decodeExpr (encodeExpr e)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust e1 eq1 -> case eq1 of
                    Refl ->
                        case isMaybe (decodeTy (encodeTy r)) of
                            IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                            IsJust r1 eq2 -> case eq2 of
                                Refl ->
                                    case isMaybe (decodeExprs (encodeExprs alts)) of
                                        IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                        IsJust alts1 eq3 -> case eq3 of
                                            Refl ->
                                                case justInj eq of
                                                    Refl ->
                                                        case decodeEncodeExprOnly e e1 eq1 of
                                                            Refl ->
                                                                case decodeEncodeTyOnly r r1 eq2 of
                                                                    Refl ->
                                                                        case decodeEncodeExprsOnly alts alts1 eq3 of Refl -> Refl
decodeEncodeExprOnly (ECaseMatch e r m u) _ eq =
    case isMaybe (decodeExpr (encodeExpr e)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust e1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy r)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust r1 eq2 -> case eq2 of
                        Refl ->
                            case isMaybe (decodeExpr (encodeExpr m)) of
                                IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                IsJust m1 eq3 -> case eq3 of
                                    Refl ->
                                        case isMaybe (decodeExpr (encodeExpr u)) of
                                            IsNothing eq4 -> case eq4 of Refl -> case eq of {}
                                            IsJust u1 eq4 -> case eq4 of
                                                Refl ->
                                                    case justInj eq of
                                                        Refl ->
                                                            case decodeEncodeExprOnly e e1 eq1 of
                                                                Refl ->
                                                                    case decodeEncodeTyOnly r r1 eq2 of
                                                                        Refl ->
                                                                            case decodeEncodeExprOnly m m1 eq3 of
                                                                                Refl ->
                                                                                    case decodeEncodeExprOnly u u1 eq4 of Refl -> Refl
decodeEncodeExprOnly (ECaseR q i e c r alts) _ eq =
    case viewMultMany q (loApp5 SECaseR (encodeTy i) (encodeExpr e) (encodeCo c) (encodeTy r) (encodeExprs alts)) of
        MMVUnsup eqU -> case eqU of Refl -> case eq of {}
        MMVMany Refl ->
            case isMaybe (decodeTy (encodeTy i)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust i1 eq1 -> case eq1 of
                    Refl ->
                        case isMaybe (decodeExpr (encodeExpr e)) of
                            IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                            IsJust e1 eq2 -> case eq2 of
                                Refl ->
                                    case isMaybe (decodeCo (encodeCo c)) of
                                        IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                        IsJust c1 eq3 -> case eq3 of
                                            Refl ->
                                                case isMaybe (decodeTy (encodeTy r)) of
                                                    IsNothing eq4 -> case eq4 of Refl -> case eq of {}
                                                    IsJust r1 eq4 -> case eq4 of
                                                        Refl ->
                                                            case isMaybe (decodeExprs (encodeExprs alts)) of
                                                                IsNothing eq5 -> case eq5 of Refl -> case eq of {}
                                                                IsJust alts1 eq5 -> case eq5 of
                                                                    Refl ->
                                                                        case justInj eq of
                                                                            Refl ->
                                                                                case decodeEncodeTyOnly i i1 eq1 of
                                                                                    Refl ->
                                                                                        case decodeEncodeExprOnly e e1 eq2 of
                                                                                            Refl ->
                                                                                                case decodeEncodeCoOnly c c1 eq3 of
                                                                                                    Refl ->
                                                                                                        case decodeEncodeTyOnly r r1 eq4 of
                                                                                                            Refl ->
                                                                                                                case decodeEncodeExprsOnly alts alts1 eq5 of Refl -> Refl
decodeEncodeExprOnly (ELet mp a e b) _ eq =
    case viewMultMany mp (loApp3 SELet (encodeTy a) (encodeExpr e) (encodeExpr b)) of
        MMVUnsup eqU -> case eqU of Refl -> case eq of {}
        MMVMany Refl ->
            case isMaybe (decodeTy (encodeTy a)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust a1 eq1 -> case eq1 of
                    Refl ->
                        case isMaybe (decodeExpr (encodeExpr e)) of
                            IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                            IsJust e1 eq2 -> case eq2 of
                                Refl ->
                                    case isMaybe (decodeExpr (encodeExpr b)) of
                                        IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                        IsJust b1 eq3 -> case eq3 of
                                            Refl ->
                                                case justInj eq of
                                                    Refl ->
                                                        case decodeEncodeTyOnly a a1 eq1 of
                                                            Refl ->
                                                                case decodeEncodeExprOnly e e1 eq2 of
                                                                    Refl ->
                                                                        case decodeEncodeExprOnly b b1 eq3 of Refl -> Refl
decodeEncodeExprOnly (EFix a e) _ eq =
    case isMaybe (decodeTy (encodeTy a)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust a1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeExpr (encodeExpr e)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust e1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeTyOnly a a1 eq1 of
                                        Refl ->
                                            case decodeEncodeExprOnly e e1 eq2 of Refl -> Refl
decodeEncodeExprOnly (ETy t) _ eq =
    case isMaybe (decodeTy (encodeTy t)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust t1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeTyOnly t t1 eq1 of Refl -> Refl
decodeEncodeExprOnly (EAbsurd r c) _ eq =
    case isMaybe (decodeTy (encodeTy r)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust r1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeCo (encodeCo c)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust c1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeTyOnly r r1 eq1 of
                                        Refl ->
                                            case decodeEncodeCoOnly c c1 eq2 of Refl -> Refl
decodeEncodeExprOnly EMultOne _ eq = case eq of {}
decodeEncodeExprOnly EMultMany _ eq = case eq of {}
decodeEncodeExprOnly (EMultMul _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ESubMult _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EPack _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EUnpackPack _ _ _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EUnpackCase _ _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EUnpackNested _ _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EUnpack _ _ _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EPrivateField _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EObservedCase _ _ _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EObservedField _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ESolo _) _ eq = case eq of {}
decodeEncodeExprOnly (ECaseSolo _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EIntAdd _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ECaseLit _ _ _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ELit _) _ eq = case eq of {}
decodeEncodeExprOnly ESize0 _ eq = case eq of {}
decodeEncodeExprOnly (ESizeUp _) _ eq = case eq of {}
decodeEncodeExprOnly (ESizeMax _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ESizeFin _) _ eq = case eq of {}
decodeEncodeExprOnly ESizeInfty _ eq = case eq of {}
decodeEncodeExprOnly (ESizeOrdLam _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ESizeSubLam _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ESizeOrdApp _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ESizeSubApp _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EDelay _ _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (EForce _ _ _) _ eq = case eq of {}
decodeEncodeExprOnly (ECoerceSize _ _) _ eq = case eq of {}

decodeEncodeExprsOnly :: foreach (es :: List Expr) (es' :: List Expr) -> decodeExprs (encodeExprs es) :~: Just es' -> es :~: es'
decodeEncodeExprsOnly [] _ eq = justInj eq
decodeEncodeExprsOnly (e : es) _ eq =
    case isMaybe (decodeExpr (encodeExpr e)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust e1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeExprs (encodeExprs es)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust es1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeExprOnly e e1 eq1 of
                                        Refl ->
                                            case decodeEncodeExprsOnly es es1 eq2 of Refl -> Refl

decodeEncodeReplOnly :: foreach (s :: Repl) (s' :: Repl) -> decodeRepl (encodeRepl s) :~: Just s' -> s :~: s'
decodeEncodeReplOnly (Repl t k e) _ eq =
    case isMaybe (decodeTy (encodeTy t)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust t1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeRArg (encodeRArg k)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust k1 eq2 -> case eq2 of
                        Refl ->
                            case isMaybe (decodeExpr (encodeExpr e)) of
                                IsNothing eq3 -> case eq3 of Refl -> case eq of {}
                                IsJust e1 eq3 -> case eq3 of
                                    Refl ->
                                        case justInj eq of
                                            Refl ->
                                                case decodeEncodeTyOnly t t1 eq1 of
                                                    Refl ->
                                                        case decodeEncodeRArgOnly k k1 eq2 of
                                                            Refl ->
                                                                case decodeEncodeExprOnly e e1 eq3 of Refl -> Refl

decodeEncodeArgOnly :: foreach (a :: Arg) (a' :: Arg) -> decodeArg (encodeArg a) :~: Just a' -> a :~: a'
decodeEncodeArgOnly (ArgTy t) _ eq =
    case isMaybe (decodeTy (encodeTy t)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust t1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeTyOnly t t1 eq1 of Refl -> Refl
decodeEncodeArgOnly (ArgCo c) _ eq =
    case isMaybe (decodeCo (encodeCo c)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust c1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeCoOnly c c1 eq1 of Refl -> Refl

decodeEncodeArgsOnly :: foreach (as :: List Arg) (as' :: List Arg) -> decodeArgs (encodeArgs as) :~: Just as' -> as :~: as'
decodeEncodeArgsOnly [] _ eq = justInj eq
decodeEncodeArgsOnly (a : as) _ eq =
    case isMaybe (decodeArg (encodeArg a)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust a1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeArgs (encodeArgs as)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust as1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeArgOnly a a1 eq1 of
                                        Refl ->
                                            case decodeEncodeArgsOnly as as1 eq2 of Refl -> Refl

decodeEncodeEntryOnly :: foreach (en :: Entry) (en' :: Entry) -> decodeEntry (encodeEntry en) :~: Just en' -> en :~: en'
decodeEncodeEntryOnly (EType k) _ eq =
    case isMaybe (decodeKind (encodeKind k)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust k1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeKindOnly k k1 eq1 of Refl -> Refl
decodeEncodeEntryOnly (ETerm a) _ eq =
    case isMaybe (decodeTy (encodeTy a)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust a1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeTyOnly a a1 eq1 of Refl -> Refl
decodeEncodeEntryOnly (ERet a) _ eq =
    case isMaybe (decodeTy (encodeTy a)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust a1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeTyOnly a a1 eq1 of Refl -> Refl
decodeEncodeEntryOnly (ECoer t1 t2) _ eq =
    case isMaybe (decodeTy (encodeTy t1)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust u1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy t2)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust u2 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeTyOnly t1 u1 eq1 of
                                        Refl ->
                                            case decodeEncodeTyOnly t2 u2 eq2 of Refl -> Refl
decodeEncodeEntryOnly (ECoerR t1 t2) _ eq =
    case isMaybe (decodeTy (encodeTy t1)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust u1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy t2)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust u2 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeTyOnly t1 u1 eq1 of
                                        Refl ->
                                            case decodeEncodeTyOnly t2 u2 eq2 of Refl -> Refl
decodeEncodeEntryOnly (ETypeR a) _ eq =
    case isMaybe (decodeTy (encodeTy a)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust a1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeTyOnly a a1 eq1 of Refl -> Refl
decodeEncodeEntryOnly (ESizeOrd _) _ eq = case eq of {}
decodeEncodeEntryOnly (ESizeSub _ _) _ eq = case eq of {}

decodeEncodeCtxOnly :: foreach (g :: List Entry) (g' :: List Entry) -> decodeCtx (encodeCtx g) :~: Just g' -> g :~: g'
decodeEncodeCtxOnly [] _ eq = justInj eq
decodeEncodeCtxOnly (en : g) _ eq =
    case isMaybe (decodeEntry (encodeEntry en)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust en1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeCtx (encodeCtx g)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust g1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeEntryOnly en en1 eq1 of
                                        Refl ->
                                            case decodeEncodeCtxOnly g g1 eq2 of Refl -> Refl

decodeEncodeSlotOnly :: foreach (s :: Slot) (s' :: Slot) -> decodeSlot (encodeSlot s) :~: Just s' -> s :~: s'
decodeEncodeSlotOnly (SEx k) _ eq =
    case isMaybe (decodeKind (encodeKind k)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust k1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeKindOnly k k1 eq1 of Refl -> Refl
decodeEncodeSlotOnly (SEq (MkEqn l r)) _ eq =
    case isMaybe (decodeTy (encodeTy l)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust l1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy r)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust r1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeTyOnly l l1 eq1 of
                                        Refl ->
                                            case decodeEncodeTyOnly r r1 eq2 of Refl -> Refl
decodeEncodeSlotOnly (SEqR (MkEqn l r)) _ eq =
    case isMaybe (decodeTy (encodeTy l)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust l1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy r)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust r1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeTyOnly l l1 eq1 of
                                        Refl ->
                                            case decodeEncodeTyOnly r r1 eq2 of Refl -> Refl
decodeEncodeSlotOnly (SField mp f) _ eq =
    case viewFieldMult mp (encodeTy f) of
        FMVUnsup eqU -> case eqU of Refl -> case eq of {}
        FMVMany Refl ->
            case isMaybe (decodeTy (encodeTy f)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust f1 eq1 -> case eq1 of
                    Refl ->
                        case justInj eq of
                            Refl ->
                                case decodeEncodeTyOnly f f1 eq1 of Refl -> Refl
        FMVOne Refl ->
            case isMaybe (decodeTy (encodeTy f)) of
                IsNothing eq1 -> case eq1 of Refl -> case eq of {}
                IsJust f1 eq1 -> case eq1 of
                    Refl ->
                        case justInj eq of
                            Refl ->
                                case decodeEncodeTyOnly f f1 eq1 of Refl -> Refl
decodeEncodeSlotOnly (SPrimField _) _ eq = case eq of {}
decodeEncodeSlotOnly (SSizeOrd _ _ _ _) _ eq = case eq of {}

decodeEncodeSlotsOnly :: foreach (ss :: List Slot) (ss' :: List Slot) -> decodeSlots (encodeSlots ss) :~: Just ss' -> ss :~: ss'
decodeEncodeSlotsOnly [] _ eq = justInj eq
decodeEncodeSlotsOnly (s : ss) _ eq =
    case isMaybe (decodeSlot (encodeSlot s)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust s1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeSlots (encodeSlots ss)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust ss1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeSlotOnly s s1 eq1 of
                                        Refl ->
                                            case decodeEncodeSlotsOnly ss ss1 eq2 of Refl -> Refl

decodeEncodeConOnly :: foreach (c :: Con) (c' :: Con) -> decodeCon (encodeCon c) :~: Just c' -> c :~: c'
decodeEncodeConOnly (MkCon slots) _ eq =
    case isMaybe (decodeSlots (encodeSlots slots)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust s1 eq1 -> case eq1 of
            Refl ->
                case justInj eq of
                    Refl ->
                        case decodeEncodeSlotsOnly slots s1 eq1 of Refl -> Refl

decodeEncodeConsOnly :: foreach (cs :: List Con) (cs' :: List Con) -> decodeCons (encodeCons cs) :~: Just cs' -> cs :~: cs'
decodeEncodeConsOnly [] _ eq = justInj eq
decodeEncodeConsOnly (c : cs) _ eq =
    case isMaybe (decodeCon (encodeCon c)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust c1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeCons (encodeCons cs)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust cs1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeConOnly c c1 eq1 of
                                        Refl ->
                                            case decodeEncodeConsOnly cs cs1 eq2 of Refl -> Refl

decodeEncodeDeclOnly :: foreach (d :: Decl) (d' :: Decl) -> decodeDecl (encodeDecl d) :~: Just d' -> d :~: d'
decodeEncodeDeclOnly (MkDecl ks cs) _ eq =
    case isMaybe (decodeKinds (encodeKinds ks)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust ks1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeCons (encodeCons cs)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust cs1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeKindsOnly ks ks1 eq1 of
                                        Refl ->
                                            case decodeEncodeConsOnly cs cs1 eq2 of Refl -> Refl
decodeEncodeDeclOnly (MkNewDecl ks rep) _ eq =
    case isMaybe (decodeKinds (encodeKinds ks)) of
        IsNothing eq1 -> case eq1 of Refl -> case eq of {}
        IsJust ks1 eq1 -> case eq1 of
            Refl ->
                case isMaybe (decodeTy (encodeTy rep)) of
                    IsNothing eq2 -> case eq2 of Refl -> case eq of {}
                    IsJust rep1 eq2 -> case eq2 of
                        Refl ->
                            case justInj eq of
                                Refl ->
                                    case decodeEncodeKindsOnly ks ks1 eq1 of
                                        Refl ->
                                            case decodeEncodeTyOnly rep rep1 eq2 of Refl -> Refl
decodeEncodeDeclOnly (MkFamilyDecl _ _ _) _ eq = case eq of {}
decodeEncodeDeclOnly (MkCoDecl _ _) _ eq = case eq of {}

--------------------------------------------------------------------------------
-- O(K) linear injectivity theorems (3 lines each)
--------------------------------------------------------------------------------

encodeNatInj :: foreach (x :: Nat) (y :: Nat) -> encodeNat x :~: encodeNat y -> x :~: y
encodeNatInj x y Refl = justInj (trans (sym (supNat x)) (supNat y))

encodeMayNatInj :: foreach (x :: Maybe Nat) (y :: Maybe Nat) -> encodeMayNat x :~: encodeMayNat y -> x :~: y
encodeMayNatInj x y Refl = justInj (trans (sym (supMayNat x)) (supMayNat y))

encodeBoolInj :: foreach (x :: Bool) (y :: Bool) -> encodeBool x :~: encodeBool y -> x :~: y
encodeBoolInj x y Refl = justInj (trans (sym (supBool x)) (supBool y))

encodeMatchFlagInj :: foreach (x :: MatchFlag) (y :: MatchFlag) -> encodeMatchFlag x :~: encodeMatchFlag y -> x :~: y
encodeMatchFlagInj x y Refl = justInj (trans (sym (supMatchFlag x)) (supMatchFlag y))

encodeRetVisInj :: foreach (x :: RetVis) (y :: RetVis) -> encodeRetVis x :~: encodeRetVis y -> x :~: y
encodeRetVisInj x y Refl = justInj (trans (sym (supRetVis x)) (supRetVis y))

encodeSlotTagInj :: foreach (x :: SlotTag) (y :: SlotTag) -> encodeSlotTag x :~: encodeSlotTag y -> x :~: y
encodeSlotTagInj x y Refl = justInj (trans (sym (supSlotTag x)) (supSlotTag y))

encodeSlotTagsInj :: foreach (x :: List SlotTag) (y :: List SlotTag) -> encodeSlotTags x :~: encodeSlotTags y -> x :~: y
encodeSlotTagsInj x y Refl = justInj (trans (sym (supSlotTags x)) (supSlotTags y))

encodeKindInj :: foreach (x :: Kind) (y :: Kind) -> SupKind x -> encodeKind x :~: encodeKind y -> x :~: y
encodeKindInj x y ok Refl = sym (decodeEncodeKindOnly y x ok)

encodeKindsInj :: foreach (x :: List Kind) (y :: List Kind) -> SupKinds x -> encodeKinds x :~: encodeKinds y -> x :~: y
encodeKindsInj x y ok Refl = sym (decodeEncodeKindsOnly y x ok)

encodeTyInj :: foreach (x :: Ty) (y :: Ty) -> SupTy x -> encodeTy x :~: encodeTy y -> x :~: y
encodeTyInj x y ok Refl = sym (decodeEncodeTyOnly y x ok)

encodeTysInj :: foreach (x :: List Ty) (y :: List Ty) -> SupTys x -> encodeTys x :~: encodeTys y -> x :~: y
encodeTysInj x y ok Refl = sym (decodeEncodeTysOnly y x ok)

encodeCoInj :: foreach (x :: Co) (y :: Co) -> SupCo x -> encodeCo x :~: encodeCo y -> x :~: y
encodeCoInj x y ok Refl = sym (decodeEncodeCoOnly y x ok)

encodeCosInj :: foreach (x :: List Co) (y :: List Co) -> SupCos x -> encodeCos x :~: encodeCos y -> x :~: y
encodeCosInj x y ok Refl = sym (decodeEncodeCosOnly y x ok)

encodeRCoInj :: foreach (x :: RCo) (y :: RCo) -> SupRCo x -> encodeRCo x :~: encodeRCo y -> x :~: y
encodeRCoInj x y ok Refl = sym (decodeEncodeRCoOnly y x ok)

encodeRArgInj :: foreach (x :: RArg) (y :: RArg) -> SupRArg x -> encodeRArg x :~: encodeRArg y -> x :~: y
encodeRArgInj x y ok Refl = sym (decodeEncodeRArgOnly y x ok)

encodeRArgsInj :: foreach (x :: List RArg) (y :: List RArg) -> SupRArgs x -> encodeRArgs x :~: encodeRArgs y -> x :~: y
encodeRArgsInj x y ok Refl = sym (decodeEncodeRArgsOnly y x ok)

encodeExprInj :: foreach (x :: Expr) (y :: Expr) -> SupExpr x -> encodeExpr x :~: encodeExpr y -> x :~: y
encodeExprInj x y ok Refl = sym (decodeEncodeExprOnly y x ok)

encodeExprsInj :: foreach (x :: List Expr) (y :: List Expr) -> SupExprs x -> encodeExprs x :~: encodeExprs y -> x :~: y
encodeExprsInj x y ok Refl = sym (decodeEncodeExprsOnly y x ok)

encodeReplInj :: foreach (x :: Repl) (y :: Repl) -> SupRepl x -> encodeRepl x :~: encodeRepl y -> x :~: y
encodeReplInj x y ok Refl = sym (decodeEncodeReplOnly y x ok)

encodeArgInj :: foreach (x :: Arg) (y :: Arg) -> SupArg x -> encodeArg x :~: encodeArg y -> x :~: y
encodeArgInj x y ok Refl = sym (decodeEncodeArgOnly y x ok)

encodeArgsInj :: foreach (x :: List Arg) (y :: List Arg) -> SupArgs x -> encodeArgs x :~: encodeArgs y -> x :~: y
encodeArgsInj x y ok Refl = sym (decodeEncodeArgsOnly y x ok)

encodeEntryInj :: foreach (x :: Entry) (y :: Entry) -> SupEntry x -> encodeEntry x :~: encodeEntry y -> x :~: y
encodeEntryInj x y ok Refl = sym (decodeEncodeEntryOnly y x ok)

encodeCtxInj :: foreach (x :: List Entry) (y :: List Entry) -> SupCtx x -> encodeCtx x :~: encodeCtx y -> x :~: y
encodeCtxInj x y ok Refl = sym (decodeEncodeCtxOnly y x ok)

encodeSlotInj :: foreach (x :: Slot) (y :: Slot) -> SupSlot x -> encodeSlot x :~: encodeSlot y -> x :~: y
encodeSlotInj x y ok Refl = sym (decodeEncodeSlotOnly y x ok)

encodeSlotsInj :: foreach (x :: List Slot) (y :: List Slot) -> SupSlots x -> encodeSlots x :~: encodeSlots y -> x :~: y
encodeSlotsInj x y ok Refl = sym (decodeEncodeSlotsOnly y x ok)

encodeConInj :: foreach (x :: Con) (y :: Con) -> SupCon x -> encodeCon x :~: encodeCon y -> x :~: y
encodeConInj x y ok Refl = sym (decodeEncodeConOnly y x ok)

encodeConsInj :: foreach (x :: List Con) (y :: List Con) -> SupCons x -> encodeCons x :~: encodeCons y -> x :~: y
encodeConsInj x y ok Refl = sym (decodeEncodeConsOnly y x ok)

encodeDeclInj :: foreach (x :: Decl) (y :: Decl) -> SupDecl x -> encodeDecl x :~: encodeDecl y -> x :~: y
encodeDeclInj x y ok Refl = sym (decodeEncodeDeclOnly y x ok)
