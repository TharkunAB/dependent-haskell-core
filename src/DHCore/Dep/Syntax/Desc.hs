{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Generic view embedding "DHCore.Dep.Syntax" into "DHCore.Dep.Desc".

See Note [Multi-sorted Desc transport] in "DHCore.Dep.Desc".
-}
module DHCore.Dep.Syntax.Desc (
    -- * Static payload equality
    eqMatchFlag (..),
    eqRetVis (..),
    eqExistsFlag (..),
    eqTermMode (..),
    eqTag (..),
    eqTags (..),

    -- * Constructor tag universe
    SynTag (..),
    eqSynTag,

    -- * View embedding and left inverse
    toDescK (..),
    toDescTy (..),
    toDescTys (..),
    toDescCo (..),
    toDescCos (..),
    toDescKCo (..),
    toDescRCo (..),
    toDescRArg (..),
    toDescRArgs (..),
    toDescSubMultCo (..),
    toDescE (..),
    toDescEs (..),
    toDescRepl (..),
    fromDescK (..),
    fromDescTy (..),
    fromDescTys (..),
    fromDescCo (..),
    fromDescCos (..),
    fromDescKCo (..),
    fromDescRCo (..),
    fromDescRArg (..),
    fromDescRArgs (..),
    fromDescSubMultCo (..),
    fromDescE (..),
    fromDescEs (..),

    -- * Left-inverse and injectivity proofs
    fromToK,
    toDescKInj,
    fromToTy,
    toDescTyInj,
    fromToTys,
    toDescTysInj,
    fromToCo,
    toDescCoInj,
    fromToCos,
    toDescCosInj,
    fromToKCo,
    toDescKCoInj,
    fromToRCo,
    toDescRCoInj,
    fromToRArg,
    toDescRArgInj,
    fromToRArgs,
    toDescRArgsInj,
    fromToSubMultCo,
    toDescSubMultCoInj,
    fromToE,
    toDescEInj,
    fromToEs,
    toDescEsInj,

    -- * Generic parameter and iterated substitution
    substParamsVar4 (..),
    substParamsTm4 (..),
    substParamsTms4 (..),
    substParamsArg4 (..),
    substParamsArgs4 (..),
    shiftRepl4N (..),
    iterSubstTm4 (..),
    iterSubstTms4 (..),
    iterSubstArg4 (..),
    iterSubstArgs4 (..),
) where

import DHCore.Dep.Desc (Arg4 (..), Repl4 (..), Tm4 (..), VarSort (..), shiftRepl4 (..), substArg4 (..), substArgs4 (..), substTm4 (..), substTms4 (..))
import DHCore.Dep.Prim (PrimLit, PrimTy, UnliftedRep, eqPrimLit, eqPrimTy, eqUnliftedRep)
import DHCore.Dep.PrimCase (eqPrimKeys)
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Dependent.Properties (eqNatMaybe)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Syntactic equality of retained binder visibility flags.
eqRetVis :: foreach (a :: RetVis) (b :: RetVis) -> Maybe (a :~: b)
eqRetVis Required Required = Just Refl
eqRetVis Specified Specified = Just Refl
eqRetVis Inferred Inferred = Just Refl
eqRetVis Dictionary Dictionary = Just Refl
eqRetVis _ _ = Nothing

-- | Syntactic equality of matchability flags.
eqMatchFlag :: foreach (a :: MatchFlag) (b :: MatchFlag) -> Maybe (a :~: b)
eqMatchFlag Matchable Matchable = Just Refl
eqMatchFlag Unmatchable Unmatchable = Just Refl
eqMatchFlag _ _ = Nothing

-- | Syntactic equality of existential flags.
eqExistsFlag :: foreach (a :: ExistsFlag) (b :: ExistsFlag) -> Maybe (a :~: b)
eqExistsFlag ExplicitExists ExplicitExists = Just Refl
eqExistsFlag ImplicitExists ImplicitExists = Just Refl
eqExistsFlag _ _ = Nothing

-- | Syntactic equality of termination modes.
eqTermMode :: foreach (a :: TermMode) (b :: TermMode) -> Maybe (a :~: b)
eqTermMode ModeP ModeP = Just Refl
eqTermMode ModeL ModeL = Just Refl
eqTermMode _ _ = Nothing

-- | Syntactic equality of slot tags.
eqTag :: foreach (a :: SlotTag) (b :: SlotTag) -> Maybe (a :~: b)
eqTag TagTy TagTy = Just Refl
eqTag TagTyK TagTyK = Just Refl
eqTag TagTyArr TagTyArr = Just Refl
eqTag TagCo TagCo = Just Refl
eqTag TagTm TagTm = Just Refl
eqTag TagPrim TagPrim = Just Refl
eqTag _ _ = Nothing

-- | Syntactic equality of slot tag lists.
eqTags :: foreach (a :: List SlotTag) (b :: List SlotTag) -> Maybe (a :~: b)
eqTags [] [] = Just Refl
eqTags (a : as) (b : bs) = case eqTag a b of
    Just Refl -> case eqTags as bs of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTags _ _ = Nothing

-- | Constructor tags with static payloads for "DHCore.Dep.Syntax".
data SynTag
    = SKType
    | SKUnboxed UnliftedRep
    | SKTy
    | SKFun
    | SKCoFun
    | STMatchability
    | STMultiplicity
    | STMultOne
    | STMultMany
    | STMultMul
    | STHidden
    | STArr TermMode
    | STAll TermMode
    | STExists ExistsFlag
    | STPi TermMode RetVis
    | STCoArr
    | STCoArrR
    | STCon Nat
    | STFam Nat
    | STPrim PrimTy
    | STApp
    | STCast
    | STCApp
    | STPro Nat Nat
    | STTm
    | SCoRefl
    | SCoSym
    | SCoTrans
    | SCoCon Nat
    | SCoFamily Nat Nat
    | SCoFamilyCong Nat
    | SCoApp
    | SCoCApp
    | SCoAppL
    | SCoAppR
    | SCoPro Nat Nat
    | SCoStep
    | SCoNth Nat
    | SCoCall
    | SCoCase
    | SCoCaseR
    | SCoFieldR Nat Nat
    | SCoCoArrL
    | SCoCoArrR
    | SCoKindDom
    | SCoMultMul
    | SCoSelMult
    | SCoSelMultR
    | SCoArr TermMode
    | SCoAll TermMode
    | SCoAllD TermMode
    | SCoExists ExistsFlag
    | SCoPi TermMode RetVis RetVis
    | SCoPiD TermMode RetVis RetVis
    | SCoCoArr
    | SCoPiDom
    | SCoDom
    | SCoCod
    | SCoInst
    | SCoInstR
    | SCoCoInst
    | SCoGRefl
    | SCoGReflFun
    | SCoLam TermMode
    | SCoLamR TermMode RetVis RetVis
    | SCoTLam TermMode
    | SCoCoLam
    | SCoFix
    | SCoLet
    | SCoAbsurd
    | SKCoRefl
    | SKCoSym
    | SKCoTrans
    | SKCoTy
    | SKCoFunK
    | SKCoCoFun
    | SKCoAllDom
    | SRCoRefl
    | SRCoReplay
    | SRCoPackPush
    | SRCoSym
    | SRCoTrans
    | SRCoSub
    | SRCoNew Nat
    | SRCoArr TermMode
    | SRCoAll TermMode
    | SRCoAllD TermMode
    | SRCoExists ExistsFlag
    | SRCoPi TermMode RetVis RetVis
    | SRCoPiD TermMode RetVis RetVis
    | SRCoCon Nat
    | SRCoApp
    | SRCoDom
    | SRCoCod
    | SRCoInst
    | SRCoInstK
    | SRCoInstArr
    | SRCoFunDom
    | SRCoFunInst
    | SRCoPiDom
    | SRCoInstR
    | SRCoCoInst
    | SRCoRCoArrL
    | SRCoRCoArrR
    | SRCoRCoInst
    | SRCoField Nat Nat
    | SRANom
    | SRARep
    | SRAPhant
    | SSMCoRefl
    | SSMCoOne TermMode
    | SSMCoArr TermMode
    | SSMCoAll TermMode
    | SSMCoPi TermMode RetVis
    | SSMCoTrans
    | SEMatch MatchFlag
    | SEMultOne
    | SEMultMany
    | SEMultMul
    | SELam TermMode
    | SELamR TermMode RetVis
    | SEApp
    | SETLam TermMode
    | SETApp
    | SECoLam
    | SECoLamR
    | SEPack
    | SEUnpack
    | SEObservedCase
    | SEObservedField
    | SEPrivateField
    | SEUnpackNested
    | SEUnpackCase
    | SEUnpackPack
    | SECoApp
    | SECoAppR
    | SECast
    | SECastR
    | SESubMult
    | SECon Nat Nat (List SlotTag)
    | SECaseLit (List PrimLit)
    | SECase
    | SECaseMatch
    | SECaseR
    | SELet
    | SEFix
    | SELit PrimLit
    | SETy
    | SEAbsurd

-- | Decide equality of syntax constructor tags.
eqSynTag :: foreach (a :: SynTag) (b :: SynTag) -> Maybe (a :~: b)
eqSynTag SKType SKType = Just Refl
eqSynTag (SKUnboxed x0) (SKUnboxed y0) =
    case eqUnliftedRep x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag SKTy SKTy = Just Refl
eqSynTag SKFun SKFun = Just Refl
eqSynTag SKCoFun SKCoFun = Just Refl
eqSynTag STMatchability STMatchability = Just Refl
eqSynTag STMultiplicity STMultiplicity = Just Refl
eqSynTag STMultOne STMultOne = Just Refl
eqSynTag STMultMany STMultMany = Just Refl
eqSynTag STMultMul STMultMul = Just Refl
eqSynTag STHidden STHidden = Just Refl
eqSynTag (STArr m0) (STArr n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (STAll m0) (STAll n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (STExists x0) (STExists y0) =
    case eqExistsFlag x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (STPi m0 x0) (STPi n0 y0) =
    case eqTermMode m0 n0 of
        Just Refl ->
            case eqRetVis x0 y0 of
                Just Refl -> Just Refl
                Nothing -> Nothing
        Nothing -> Nothing
eqSynTag STCoArr STCoArr = Just Refl
eqSynTag STCoArrR STCoArrR = Just Refl
eqSynTag (STCon x0) (STCon y0) =
    case eqNatMaybe x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (STFam x0) (STFam y0) =
    case eqNatMaybe x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (STPrim x0) (STPrim y0) =
    case eqPrimTy x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag STApp STApp = Just Refl
eqSynTag STCast STCast = Just Refl
eqSynTag STCApp STCApp = Just Refl
eqSynTag (STPro x0 x1) (STPro y0 y1) =
    case eqNatMaybe x0 y0 of
        Just Refl -> case eqNatMaybe x1 y1 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
eqSynTag STTm STTm = Just Refl
eqSynTag SCoRefl SCoRefl = Just Refl
eqSynTag SCoSym SCoSym = Just Refl
eqSynTag SCoTrans SCoTrans = Just Refl
eqSynTag (SCoCon x0) (SCoCon y0) =
    case eqNatMaybe x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SCoFamily x0 x1) (SCoFamily y0 y1) =
    case eqNatMaybe x0 y0 of
        Just Refl -> case eqNatMaybe x1 y1 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
eqSynTag (SCoFamilyCong x0) (SCoFamilyCong y0) =
    case eqNatMaybe x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag SCoApp SCoApp = Just Refl
eqSynTag SCoCApp SCoCApp = Just Refl
eqSynTag SCoAppL SCoAppL = Just Refl
eqSynTag SCoAppR SCoAppR = Just Refl
eqSynTag (SCoPro x0 x1) (SCoPro y0 y1) =
    case eqNatMaybe x0 y0 of
        Just Refl -> case eqNatMaybe x1 y1 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
eqSynTag SCoStep SCoStep = Just Refl
eqSynTag (SCoNth x0) (SCoNth y0) =
    case eqNatMaybe x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag SCoCall SCoCall = Just Refl
eqSynTag SCoCase SCoCase = Just Refl
eqSynTag SCoCaseR SCoCaseR = Just Refl
eqSynTag (SCoFieldR x0 x1) (SCoFieldR y0 y1) =
    case eqNatMaybe x0 y0 of
        Just Refl -> case eqNatMaybe x1 y1 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
eqSynTag SCoCoArrL SCoCoArrL = Just Refl
eqSynTag SCoCoArrR SCoCoArrR = Just Refl
eqSynTag SCoKindDom SCoKindDom = Just Refl
eqSynTag SCoMultMul SCoMultMul = Just Refl
eqSynTag SCoSelMult SCoSelMult = Just Refl
eqSynTag SCoSelMultR SCoSelMultR = Just Refl
eqSynTag (SCoArr m0) (SCoArr n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SCoAll m0) (SCoAll n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SCoAllD m0) (SCoAllD n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SCoExists x0) (SCoExists y0) =
    case eqExistsFlag x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SCoPi m0 x0 x1) (SCoPi n0 y0 y1) =
    case eqTermMode m0 n0 of
        Just Refl ->
            case eqRetVis x0 y0 of
                Just Refl -> case eqRetVis x1 y1 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
        Nothing -> Nothing
eqSynTag (SCoPiD m0 x0 x1) (SCoPiD n0 y0 y1) =
    case eqTermMode m0 n0 of
        Just Refl ->
            case eqRetVis x0 y0 of
                Just Refl -> case eqRetVis x1 y1 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
        Nothing -> Nothing
eqSynTag SCoCoArr SCoCoArr = Just Refl
eqSynTag SCoPiDom SCoPiDom = Just Refl
eqSynTag SCoDom SCoDom = Just Refl
eqSynTag SCoCod SCoCod = Just Refl
eqSynTag SCoInst SCoInst = Just Refl
eqSynTag SCoInstR SCoInstR = Just Refl
eqSynTag SCoCoInst SCoCoInst = Just Refl
eqSynTag SCoGRefl SCoGRefl = Just Refl
eqSynTag SCoGReflFun SCoGReflFun = Just Refl
eqSynTag (SCoLam m0) (SCoLam n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SCoLamR m0 x0 x1) (SCoLamR n0 y0 y1) =
    case eqTermMode m0 n0 of
        Just Refl ->
            case eqRetVis x0 y0 of
                Just Refl -> case eqRetVis x1 y1 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
        Nothing -> Nothing
eqSynTag (SCoTLam m0) (SCoTLam n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag SCoCoLam SCoCoLam = Just Refl
eqSynTag SCoFix SCoFix = Just Refl
eqSynTag SCoLet SCoLet = Just Refl
eqSynTag SCoAbsurd SCoAbsurd = Just Refl
eqSynTag SKCoRefl SKCoRefl = Just Refl
eqSynTag SKCoSym SKCoSym = Just Refl
eqSynTag SKCoTrans SKCoTrans = Just Refl
eqSynTag SKCoTy SKCoTy = Just Refl
eqSynTag SKCoFunK SKCoFunK = Just Refl
eqSynTag SKCoCoFun SKCoCoFun = Just Refl
eqSynTag SKCoAllDom SKCoAllDom = Just Refl
eqSynTag SRCoRefl SRCoRefl = Just Refl
eqSynTag SRCoReplay SRCoReplay = Just Refl
eqSynTag SRCoPackPush SRCoPackPush = Just Refl
eqSynTag SRCoSym SRCoSym = Just Refl
eqSynTag SRCoTrans SRCoTrans = Just Refl
eqSynTag SRCoSub SRCoSub = Just Refl
eqSynTag (SRCoNew x0) (SRCoNew y0) =
    case eqNatMaybe x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SRCoArr m0) (SRCoArr n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SRCoAll m0) (SRCoAll n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SRCoAllD m0) (SRCoAllD n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SRCoExists x0) (SRCoExists y0) =
    case eqExistsFlag x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SRCoPi m0 x0 x1) (SRCoPi n0 y0 y1) =
    case eqTermMode m0 n0 of
        Just Refl ->
            case eqRetVis x0 y0 of
                Just Refl -> case eqRetVis x1 y1 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
        Nothing -> Nothing
eqSynTag (SRCoPiD m0 x0 x1) (SRCoPiD n0 y0 y1) =
    case eqTermMode m0 n0 of
        Just Refl ->
            case eqRetVis x0 y0 of
                Just Refl -> case eqRetVis x1 y1 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
        Nothing -> Nothing
eqSynTag (SRCoCon x0) (SRCoCon y0) =
    case eqNatMaybe x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag SRCoApp SRCoApp = Just Refl
eqSynTag SRCoDom SRCoDom = Just Refl
eqSynTag SRCoCod SRCoCod = Just Refl
eqSynTag SRCoInst SRCoInst = Just Refl
eqSynTag SRCoInstK SRCoInstK = Just Refl
eqSynTag SRCoInstArr SRCoInstArr = Just Refl
eqSynTag SRCoFunDom SRCoFunDom = Just Refl
eqSynTag SRCoFunInst SRCoFunInst = Just Refl
eqSynTag SRCoPiDom SRCoPiDom = Just Refl
eqSynTag SRCoInstR SRCoInstR = Just Refl
eqSynTag SRCoCoInst SRCoCoInst = Just Refl
eqSynTag SRCoRCoArrL SRCoRCoArrL = Just Refl
eqSynTag SRCoRCoArrR SRCoRCoArrR = Just Refl
eqSynTag SRCoRCoInst SRCoRCoInst = Just Refl
eqSynTag (SRCoField x0 x1) (SRCoField y0 y1) =
    case eqNatMaybe x0 y0 of
        Just Refl -> case eqNatMaybe x1 y1 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
eqSynTag SRANom SRANom = Just Refl
eqSynTag SRARep SRARep = Just Refl
eqSynTag SRAPhant SRAPhant = Just Refl
eqSynTag SSMCoRefl SSMCoRefl = Just Refl
eqSynTag (SSMCoOne m0) (SSMCoOne n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SSMCoArr m0) (SSMCoArr n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SSMCoAll m0) (SSMCoAll n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SSMCoPi m0 x0) (SSMCoPi n0 y0) =
    case eqTermMode m0 n0 of
        Just Refl ->
            case eqRetVis x0 y0 of
                Just Refl -> Just Refl
                Nothing -> Nothing
        Nothing -> Nothing
eqSynTag SSMCoTrans SSMCoTrans = Just Refl
eqSynTag (SEMatch x0) (SEMatch y0) =
    case eqMatchFlag x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag SEMultOne SEMultOne = Just Refl
eqSynTag SEMultMany SEMultMany = Just Refl
eqSynTag SEMultMul SEMultMul = Just Refl
eqSynTag (SELam m0) (SELam n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag (SELamR m0 x0) (SELamR n0 y0) =
    case eqTermMode m0 n0 of
        Just Refl ->
            case eqRetVis x0 y0 of
                Just Refl -> Just Refl
                Nothing -> Nothing
        Nothing -> Nothing
eqSynTag SEApp SEApp = Just Refl
eqSynTag (SETLam m0) (SETLam n0) =
    case eqTermMode m0 n0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag SETApp SETApp = Just Refl
eqSynTag SECoLam SECoLam = Just Refl
eqSynTag SECoLamR SECoLamR = Just Refl
eqSynTag SEPack SEPack = Just Refl
eqSynTag SEUnpack SEUnpack = Just Refl
eqSynTag SEObservedCase SEObservedCase = Just Refl
eqSynTag SEObservedField SEObservedField = Just Refl
eqSynTag SEPrivateField SEPrivateField = Just Refl
eqSynTag SEUnpackNested SEUnpackNested = Just Refl
eqSynTag SEUnpackCase SEUnpackCase = Just Refl
eqSynTag SEUnpackPack SEUnpackPack = Just Refl
eqSynTag SECoApp SECoApp = Just Refl
eqSynTag SECoAppR SECoAppR = Just Refl
eqSynTag SECast SECast = Just Refl
eqSynTag SECastR SECastR = Just Refl
eqSynTag SESubMult SESubMult = Just Refl
eqSynTag (SECon x0 x1 x2) (SECon y0 y1 y2) =
    case eqNatMaybe x0 y0 of
        Just Refl -> case eqNatMaybe x1 y1 of
            Just Refl -> case eqTags x2 y2 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
eqSynTag (SECaseLit x0) (SECaseLit y0) =
    case eqPrimKeys x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag SECase SECase = Just Refl
eqSynTag SECaseMatch SECaseMatch = Just Refl
eqSynTag SECaseR SECaseR = Just Refl
eqSynTag SELet SELet = Just Refl
eqSynTag SEFix SEFix = Just Refl
eqSynTag (SELit x0) (SELit y0) =
    case eqPrimLit x0 y0 of
        Just Refl -> Just Refl
        Nothing -> Nothing
eqSynTag SETy SETy = Just Refl
eqSynTag SEAbsurd SEAbsurd = Just Refl
eqSynTag _ _ = Nothing

-- | Embed 'Kind' into 'Tm4'.
toDescK :: Kind -> Tm4 SynTag
toDescK KType = DCon SKType []
toDescK (KUnboxed a0) = DCon (SKUnboxed a0) []
toDescK (KTy a0) = DCon SKTy [AOne (toDescTy a0)]
toDescK (KFun a0 a1 a2) = DCon SKFun [AOne (toDescTy a0), AOne (toDescK a1), AUnder (AOne (toDescK a2))]
toDescK (KCoFun a0 a1 a2) = DCon SKCoFun [AOne (toDescTy a0), AOne (toDescTy a1), AUnder (AOne (toDescK a2))]

-- | Embed 'Ty' into 'Tm4'.
toDescTy :: Ty -> Tm4 SynTag
toDescTy (TVar x) = DVar VTy x
toDescTy TMatchability = DCon STMatchability []
toDescTy TMultiplicity = DCon STMultiplicity []
toDescTy TMultOne = DCon STMultOne []
toDescTy TMultMany = DCon STMultMany []
toDescTy (TMultMul a0 a1) = DCon STMultMul [AOne (toDescTy a0), AOne (toDescTy a1)]
toDescTy (THidden a0) = DCon STHidden [AOne (toDescE a0)]
toDescTy (TArr tm a0 a1 a2 a3) = DCon (STArr tm) [AOne (toDescTy a0), AOne (toDescTy a1), AOne (toDescTy a2), AOne (toDescTy a3)]
toDescTy (TAll tm a0 a1 a2) = DCon (STAll tm) [AOne (toDescTy a0), AOne (toDescK a1), AUnder (AOne (toDescTy a2))]
toDescTy (TExists a0 a1 a2) = DCon (STExists a0) [AOne (toDescK a1), AUnder (AOne (toDescTy a2))]
toDescTy (TPi tm a0 a1 a2 a3) = DCon (STPi tm a0) [AOne (toDescTy a1), AOne (toDescTy a2), AUnder (AOne (toDescTy a3))]
toDescTy (TCoArr a0 a1 a2) = DCon STCoArr [AOne (toDescTy a0), AOne (toDescTy a1), AUnder (AOne (toDescTy a2))]
toDescTy (TCoArrR a0 a1 a2) = DCon STCoArrR [AOne (toDescTy a0), AOne (toDescTy a1), AUnder (AOne (toDescTy a2))]
toDescTy (TCon a0) = DCon (STCon a0) []
toDescTy (TFam a0 a1) = DCon (STFam a0) [AMany (toDescTys a1)]
toDescTy (TPrim a0) = DCon (STPrim a0) []
toDescTy (TApp a0 a1) = DCon STApp [AOne (toDescTy a0), AOne (toDescTy a1)]
toDescTy (TCast a0 a1) = DCon STCast [AOne (toDescTy a0), AOne (toDescKCo a1)]
toDescTy (TCApp a0 a1) = DCon STCApp [AOne (toDescTy a0), AOne (toDescCo a1)]
toDescTy (TPro a0 a1 a2 a3) = DCon (STPro a0 a1) [AMany (toDescTys a2), AMany (toDescTys a3)]
toDescTy (TTm a0) = DCon STTm [AOne (toDescE a0)]

-- | Embed 'Co' into 'Tm4'.
toDescCo :: Co -> Tm4 SynTag
toDescCo (CoVar x) = DVar VCo x
toDescCo (CoRefl a0) = DCon SCoRefl [AOne (toDescTy a0)]
toDescCo (CoSym a0) = DCon SCoSym [AOne (toDescCo a0)]
toDescCo (CoTrans a0 a1) = DCon SCoTrans [AOne (toDescCo a0), AOne (toDescCo a1)]
toDescCo (CoCon a0 a1) = DCon (SCoCon a0) [AMany (toDescCos a1)]
toDescCo (CoFamily a0 a1 a2 a3) = DCon (SCoFamily a0 a1) [AMany (toDescTys a2), AMany (toDescTys a3)]
toDescCo (CoFamilyCong a0 a1) = DCon (SCoFamilyCong a0) [AMany (toDescCos a1)]
toDescCo (CoApp a0 a1) = DCon SCoApp [AOne (toDescCo a0), AOne (toDescCo a1)]
toDescCo (CoCApp a0 a1 a2) = DCon SCoCApp [AOne (toDescCo a0), AOne (toDescCo a1), AOne (toDescCo a2)]
toDescCo (CoAppL a0) = DCon SCoAppL [AOne (toDescCo a0)]
toDescCo (CoAppR a0) = DCon SCoAppR [AOne (toDescCo a0)]
toDescCo (CoPro a0 a1 a2 a3) = DCon (SCoPro a0 a1) [AMany (toDescTys a2), AMany (toDescCos a3)]
toDescCo (CoStep a0 a1) = DCon SCoStep [AOne (toDescE a0), AOne (toDescE a1)]
toDescCo (CoNth a0 a1) = DCon (SCoNth a0) [AOne (toDescCo a1)]
toDescCo (CoCall a0 a1) = DCon SCoCall [AOne (toDescE a0), AMany (toDescCos a1)]
toDescCo (CoCase a0 a1 a2 a3) = DCon SCoCase [AOne (toDescTy a0), AOne (toDescCo a1), AOne (toDescCo a2), AMany (toDescCos a3)]
toDescCo (CoCaseR a0 a1 a2 a3 a4 a5 a6) = DCon SCoCaseR [AOne (toDescTy a0), AOne (toDescCo a1), AOne (toDescCo a2), AOne (toDescCo a3), AOne (toDescCo a4), AOne (toDescCo a5), AMany (toDescCos a6)]
toDescCo (CoFieldR a0 a1 a2 a3 a4 a5) = DCon (SCoFieldR a0 a1) [AMany (toDescTys a2), AMany (toDescRArgs a3), AMany (toDescEs a4), AOne (toDescRCo a5)]
toDescCo (CoCoArrL a0) = DCon SCoCoArrL [AOne (toDescRCo a0)]
toDescCo (CoCoArrR a0) = DCon SCoCoArrR [AOne (toDescRCo a0)]
toDescCo (CoKindDom a0) = DCon SCoKindDom [AOne (toDescKCo a0)]
toDescCo (CoMultMul a0 a1) = DCon SCoMultMul [AOne (toDescCo a0), AOne (toDescCo a1)]
toDescCo (CoSelMult a0) = DCon SCoSelMult [AOne (toDescCo a0)]
toDescCo (CoSelMultR a0) = DCon SCoSelMultR [AOne (toDescRCo a0)]
toDescCo (CoArr tm a0 a1 a2 a3) = DCon (SCoArr tm) [AOne (toDescTy a0), AOne (toDescCo a1), AOne (toDescCo a2), AOne (toDescCo a3)]
toDescCo (CoAll tm a0 a1 a2) = DCon (SCoAll tm) [AOne (toDescTy a0), AOne (toDescK a1), AUnder (AOne (toDescCo a2))]
toDescCo (CoAllD tm a0 a1 a2) = DCon (SCoAllD tm) [AOne (toDescCo a0), AOne (toDescKCo a1), AUnder (AOne (toDescCo a2))]
toDescCo (CoExists a0 a1) = DCon (SCoExists a0) [AOne (toDescCo a1)]
toDescCo (CoPi tm a0 a1 a2 a3 a4) = DCon (SCoPi tm a0 a1) [AOne (toDescTy a2), AOne (toDescTy a3), AUnder (AOne (toDescCo a4))]
toDescCo (CoPiD tm a0 a1 a2 a3 a4) = DCon (SCoPiD tm a0 a1) [AOne (toDescCo a2), AOne (toDescCo a3), AUnder (AOne (toDescCo a4))]
toDescCo (CoCoArr a0 a1 a2) = DCon SCoCoArr [AOne (toDescCo a0), AOne (toDescCo a1), AUnder (AOne (toDescCo a2))]
toDescCo (CoPiDom a0) = DCon SCoPiDom [AOne (toDescCo a0)]
toDescCo (CoDom a0) = DCon SCoDom [AOne (toDescCo a0)]
toDescCo (CoCod a0) = DCon SCoCod [AOne (toDescCo a0)]
toDescCo (CoInst a0 a1) = DCon SCoInst [AOne (toDescCo a0), AOne (toDescCo a1)]
toDescCo (CoInstR a0 a1) = DCon SCoInstR [AOne (toDescCo a0), AOne (toDescCo a1)]
toDescCo (CoCoInst a0 a1 a2) = DCon SCoCoInst [AOne (toDescCo a0), AOne (toDescCo a1), AOne (toDescCo a2)]
toDescCo (CoGRefl a0 a1) = DCon SCoGRefl [AOne (toDescTy a0), AOne (toDescCo a1)]
toDescCo (CoGReflFun a0 a1) = DCon SCoGReflFun [AOne (toDescTy a0), AOne (toDescKCo a1)]
toDescCo (CoLam tm a0 a1 a2) = DCon (SCoLam tm) [AOne (toDescTy a0), AOne (toDescCo a1), AUnder (AOne (toDescCo a2))]
toDescCo (CoLamR tm a0 a1 a2 a3 a4) = DCon (SCoLamR tm a0 a1) [AOne (toDescTy a2), AOne (toDescCo a3), AUnder (AOne (toDescCo a4))]
toDescCo (CoTLam tm a0 a1) = DCon (SCoTLam tm) [AOne (toDescKCo a0), AUnder (AOne (toDescCo a1))]
toDescCo (CoCoLam a0 a1 a2) = DCon SCoCoLam [AOne (toDescCo a0), AOne (toDescCo a1), AUnder (AOne (toDescCo a2))]
toDescCo (CoFix a0 a1) = DCon SCoFix [AOne (toDescCo a0), AUnder (AOne (toDescCo a1))]
toDescCo (CoLet a0 a1 a2 a3) = DCon SCoLet [AOne (toDescTy a0), AOne (toDescCo a1), AOne (toDescCo a2), AUnder (AOne (toDescCo a3))]
toDescCo (CoAbsurd a0 a1 a2) = DCon SCoAbsurd [AOne (toDescCo a0), AOne (toDescCo a1), AOne (toDescCo a2)]

-- | Embed 'KCo' into 'Tm4'.
toDescKCo :: KCo -> Tm4 SynTag
toDescKCo (KCoRefl a0) = DCon SKCoRefl [AOne (toDescK a0)]
toDescKCo (KCoSym a0) = DCon SKCoSym [AOne (toDescKCo a0)]
toDescKCo (KCoTrans a0 a1) = DCon SKCoTrans [AOne (toDescKCo a0), AOne (toDescKCo a1)]
toDescKCo (KCoTy a0) = DCon SKCoTy [AOne (toDescCo a0)]
toDescKCo (KCoFunK a0 a1 a2) = DCon SKCoFunK [AOne (toDescCo a0), AOne (toDescKCo a1), AUnder (AOne (toDescKCo a2))]
toDescKCo (KCoCoFun a0 a1 a2) = DCon SKCoCoFun [AOne (toDescCo a0), AOne (toDescCo a1), AUnder (AOne (toDescKCo a2))]
toDescKCo (KCoAllDom a0) = DCon SKCoAllDom [AOne (toDescRCo a0)]

-- | Embed 'RCo' into 'Tm4'.
toDescRCo :: RCo -> Tm4 SynTag
toDescRCo (RCoVar x) = DVar VRCo x
toDescRCo (RCoRefl a0) = DCon SRCoRefl [AOne (toDescTy a0)]
toDescRCo (RCoReplay a0 a1 a2 a3) = DCon SRCoReplay [AOne (toDescTy a0), AOne (toDescTy a1), AOne (toDescE a2), AOne (toDescE a3)]
toDescRCo (RCoPackPush a0 a1 a2 a3) = DCon SRCoPackPush [AOne (toDescTy a0), AOne (toDescTy a1), AOne (toDescE a2), AOne (toDescRCo a3)]
toDescRCo (RCoSym a0) = DCon SRCoSym [AOne (toDescRCo a0)]
toDescRCo (RCoTrans a0 a1) = DCon SRCoTrans [AOne (toDescRCo a0), AOne (toDescRCo a1)]
toDescRCo (RCoSub a0) = DCon SRCoSub [AOne (toDescCo a0)]
toDescRCo (RCoNew a0 a1) = DCon (SRCoNew a0) [AMany (toDescTys a1)]
toDescRCo (RCoArr tm a0 a1 a2 a3) = DCon (SRCoArr tm) [AOne (toDescTy a0), AOne (toDescCo a1), AOne (toDescRCo a2), AOne (toDescRCo a3)]
toDescRCo (RCoAll tm a0 a1 a2) = DCon (SRCoAll tm) [AOne (toDescTy a0), AOne (toDescK a1), AUnder (AOne (toDescRCo a2))]
toDescRCo (RCoAllD tm a0 a1 a2) = DCon (SRCoAllD tm) [AOne (toDescCo a0), AOne (toDescKCo a1), AUnder (AOne (toDescRCo a2))]
toDescRCo (RCoExists a0 a1) = DCon (SRCoExists a0) [AOne (toDescRCo a1)]
toDescRCo (RCoPi tm a0 a1 a2 a3 a4) = DCon (SRCoPi tm a0 a1) [AOne (toDescTy a2), AOne (toDescTy a3), AUnder (AOne (toDescRCo a4))]
toDescRCo (RCoPiD tm a0 a1 a2 a3 a4) = DCon (SRCoPiD tm a0 a1) [AOne (toDescCo a2), AOne (toDescCo a3), AUnder (AOne (toDescRCo a4))]
toDescRCo (RCoCon a0 a1) = DCon (SRCoCon a0) [AMany (toDescRArgs a1)]
toDescRCo (RCoApp a0 a1) = DCon SRCoApp [AOne (toDescRCo a0), AOne (toDescCo a1)]
toDescRCo (RCoDom a0) = DCon SRCoDom [AOne (toDescRCo a0)]
toDescRCo (RCoCod a0) = DCon SRCoCod [AOne (toDescRCo a0)]
toDescRCo (RCoInst a0 a1) = DCon SRCoInst [AOne (toDescRCo a0), AOne (toDescTy a1)]
toDescRCo (RCoInstK a0 a1) = DCon SRCoInstK [AOne (toDescRCo a0), AOne (toDescTy a1)]
toDescRCo (RCoInstArr a0 a1) = DCon SRCoInstArr [AOne (toDescRCo a0), AOne (toDescTy a1)]
toDescRCo (RCoFunDom a0) = DCon SRCoFunDom [AOne (toDescRCo a0)]
toDescRCo (RCoFunInst a0 a1) = DCon SRCoFunInst [AOne (toDescRCo a0), AOne (toDescE a1)]
toDescRCo (RCoPiDom a0) = DCon SRCoPiDom [AOne (toDescRCo a0)]
toDescRCo (RCoInstR a0 a1) = DCon SRCoInstR [AOne (toDescRCo a0), AOne (toDescE a1)]
toDescRCo (RCoCoInst a0 a1) = DCon SRCoCoInst [AOne (toDescRCo a0), AOne (toDescCo a1)]
toDescRCo (RCoRCoArrL a0) = DCon SRCoRCoArrL [AOne (toDescRCo a0)]
toDescRCo (RCoRCoArrR a0) = DCon SRCoRCoArrR [AOne (toDescRCo a0)]
toDescRCo (RCoRCoInst a0 a1) = DCon SRCoRCoInst [AOne (toDescRCo a0), AOne (toDescRCo a1)]
toDescRCo (RCoField a0 a1 a2 a3 a4 a5) = DCon (SRCoField a0 a1) [AMany (toDescTys a2), AMany (toDescRArgs a3), AMany (toDescEs a4), AOne (toDescRCo a5)]

-- | Embed 'RArg' into 'Tm4'.
toDescRArg :: RArg -> Tm4 SynTag
toDescRArg (RANom a0) = DCon SRANom [AOne (toDescCo a0)]
toDescRArg (RARep a0) = DCon SRARep [AOne (toDescRCo a0)]
toDescRArg (RAPhant a0 a1) = DCon SRAPhant [AOne (toDescTy a0), AOne (toDescTy a1)]

-- | Embed 'SubMultCo' into 'Tm4'.
toDescSubMultCo :: SubMultCo -> Tm4 SynTag
toDescSubMultCo (SMCoRefl a0) = DCon SSMCoRefl [AOne (toDescTy a0)]
toDescSubMultCo (SMCoOne tm a0 a1 a2 a3) = DCon (SSMCoOne tm) [AOne (toDescTy a0), AOne (toDescTy a1), AOne (toDescTy a2), AOne (toDescTy a3)]
toDescSubMultCo (SMCoArr tm a0 a1 a2 a3) = DCon (SSMCoArr tm) [AOne (toDescTy a0), AOne (toDescTy a1), AOne (toDescSubMultCo a2), AOne (toDescSubMultCo a3)]
toDescSubMultCo (SMCoAll tm a0 a1 a2) = DCon (SSMCoAll tm) [AOne (toDescTy a0), AOne (toDescK a1), AUnder (AOne (toDescSubMultCo a2))]
toDescSubMultCo (SMCoPi tm a0 a1 a2 a3) = DCon (SSMCoPi tm a0) [AOne (toDescTy a1), AOne (toDescTy a2), AUnder (AOne (toDescSubMultCo a3))]
toDescSubMultCo (SMCoTrans a0 a1) = DCon SSMCoTrans [AOne (toDescSubMultCo a0), AOne (toDescSubMultCo a1)]

-- | Embed 'Expr' into 'Tm4'.
toDescE :: Expr -> Tm4 SynTag
toDescE (EVar x) = DVar VEx x
toDescE (EMatch a0) = DCon (SEMatch a0) []
toDescE EMultOne = DCon SEMultOne []
toDescE EMultMany = DCon SEMultMany []
toDescE (EMultMul a0 a1) = DCon SEMultMul [AOne (toDescE a0), AOne (toDescE a1)]
toDescE (ELam tm a0 a1 a2) = DCon (SELam tm) [AOne (toDescTy a0), AOne (toDescTy a1), AUnder (AOne (toDescE a2))]
toDescE (ELamR tm a0 a1 a2 a3) = DCon (SELamR tm a0) [AOne (toDescTy a1), AOne (toDescTy a2), AUnder (AOne (toDescE a3))]
toDescE (EApp a0 a1) = DCon SEApp [AOne (toDescE a0), AOne (toDescE a1)]
toDescE (ETLam tm a0 a1) = DCon (SETLam tm) [AOne (toDescK a0), AUnder (AOne (toDescE a1))]
toDescE (ETApp a0 a1) = DCon SETApp [AOne (toDescE a0), AOne (toDescTy a1)]
toDescE (ECoLam a0 a1 a2) = DCon SECoLam [AOne (toDescTy a0), AOne (toDescTy a1), AUnder (AOne (toDescE a2))]
toDescE (ECoLamR a0 a1 a2) = DCon SECoLamR [AOne (toDescTy a0), AOne (toDescTy a1), AUnder (AOne (toDescE a2))]
toDescE (EPack a0 a1 a2) = DCon SEPack [AOne (toDescTy a0), AOne (toDescTy a1), AOne (toDescE a2)]
toDescE (EUnpack a0 a1 a2 a3 a4) = DCon SEUnpack [AOne (toDescTy a0), AOne (toDescTy a1), AOne (toDescE a2), AOne (toDescTy a3), AUnder (AUnder (AOne (toDescE a4)))]
toDescE (EObservedCase a0 a1 a2 a3 a4) = DCon SEObservedCase [AOne (toDescTy a0), AOne (toDescE a1), AOne (toDescE a2), AOne (toDescTy a3), AUnder (AUnder (AMany (toDescEs a4)))]
toDescE (EObservedField a0 a1 a2) = DCon SEObservedField [AOne (toDescTy a0), AOne (toDescE a1), AOne (toDescE a2)]
toDescE (EPrivateField a0 a1 a2) = DCon SEPrivateField [AOne (toDescTy a0), AOne (toDescE a1), AOne (toDescE a2)]
toDescE (EUnpackNested a0 a1 a2 a3) = DCon SEUnpackNested [AOne (toDescTy a0), AOne (toDescE a1), AOne (toDescTy a2), AUnder (AUnder (AMany (toDescEs a3)))]
toDescE (EUnpackCase a0 a1 a2 a3) = DCon SEUnpackCase [AOne (toDescTy a0), AOne (toDescE a1), AOne (toDescTy a2), AUnder (AMany (toDescEs a3))]
toDescE (EUnpackPack a0 a1 a2 a3 a4) = DCon SEUnpackPack [AOne (toDescTy a0), AOne (toDescTy a1), AOne (toDescTy a2), AOne (toDescE a3), AUnder (AUnder (AOne (toDescE a4)))]
toDescE (ECoApp a0 a1) = DCon SECoApp [AOne (toDescE a0), AOne (toDescCo a1)]
toDescE (ECoAppR a0 a1) = DCon SECoAppR [AOne (toDescE a0), AOne (toDescRCo a1)]
toDescE (ECast a0 a1) = DCon SECast [AOne (toDescE a0), AOne (toDescCo a1)]
toDescE (ECastR a0 a1) = DCon SECastR [AOne (toDescE a0), AOne (toDescRCo a1)]
toDescE (ESubMult a0 a1) = DCon SESubMult [AOne (toDescE a0), AOne (toDescSubMultCo a1)]
toDescE (ECon a0 a1 a2 a3 a4 a5 a6) = DCon (SECon a0 a1 a3) [AMany (toDescTys a2), AMany (toDescTys a4), AMany (toDescRArgs a5), AMany (toDescEs a6)]
toDescE (ECaseLit a0 a1 a2 a3 a4) = DCon (SECaseLit a2) [AOne (toDescE a0), AOne (toDescTy a1), AUnder (AMany (toDescEs a3)), AUnder (AOne (toDescE a4))]
toDescE (ECase a0 a1 a2 a3) = DCon SECase [AOne (toDescTy a0), AOne (toDescE a1), AOne (toDescTy a2), AMany (toDescEs a3)]
toDescE (ECaseMatch a0 a1 a2 a3) = DCon SECaseMatch [AOne (toDescE a0), AOne (toDescTy a1), AOne (toDescE a2), AOne (toDescE a3)]
toDescE (ECaseR a0 a1 a2 a3 a4 a5) = DCon SECaseR [AOne (toDescTy a0), AOne (toDescTy a1), AOne (toDescE a2), AOne (toDescCo a3), AOne (toDescTy a4), AMany (toDescEs a5)]
toDescE (ELet a0 a1 a2 a3) = DCon SELet [AOne (toDescTy a0), AOne (toDescTy a1), AOne (toDescE a2), AUnder (AOne (toDescE a3))]
toDescE (EFix a0 a1) = DCon SEFix [AOne (toDescTy a0), AUnder (AOne (toDescE a1))]
toDescE (ELit a0) = DCon (SELit a0) []
toDescE (ETy a0) = DCon SETy [AOne (toDescTy a0)]
toDescE (EAbsurd a0 a1) = DCon SEAbsurd [AOne (toDescTy a0), AOne (toDescCo a1)]

-- | Embed 'List Ty' into 'Tm4'.
toDescTys :: List Ty -> List (Tm4 SynTag)
toDescTys [] = []
toDescTys (x : xs) = toDescTy x : toDescTys xs

-- | Embed 'List Co' into 'Tm4'.
toDescCos :: List Co -> List (Tm4 SynTag)
toDescCos [] = []
toDescCos (x : xs) = toDescCo x : toDescCos xs

-- | Embed 'List RArg' into 'Tm4'.
toDescRArgs :: List RArg -> List (Tm4 SynTag)
toDescRArgs [] = []
toDescRArgs (x : xs) = toDescRArg x : toDescRArgs xs

-- | Embed 'List Expr' into 'Tm4'.
toDescEs :: List Expr -> List (Tm4 SynTag)
toDescEs [] = []
toDescEs (x : xs) = toDescE x : toDescEs xs

-- | Embed 'Repl' into 'Repl4'.
toDescRepl :: Repl -> Repl4 SynTag
toDescRepl (Repl t (RANom k) e) = Repl4 (toDescTy t) (toDescCo k) (toDescRCo (RCoSub k)) (toDescE e)
toDescRepl (Repl t (RARep r) e) =
    Repl4
        (toDescTy t)
        (toDescCo (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
        (toDescRCo r)
        (toDescE e)
toDescRepl (Repl t (RAPhant _ _) e) =
    Repl4
        (toDescTy t)
        (toDescCo (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
        (toDescRCo (RCoSub (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))))
        (toDescE e)

-- | Left inverse of 'toDescK'.
fromDescK :: Tm4 SynTag -> Kind
fromDescK (DCon SKType []) = KType
fromDescK (DCon (SKUnboxed a0) []) = KUnboxed a0
fromDescK (DCon SKTy [AOne a0]) = KTy (fromDescTy a0)
fromDescK (DCon SKFun [AOne a0, AOne a1, AUnder (AOne a2)]) = KFun (fromDescTy a0) (fromDescK a1) (fromDescK a2)
fromDescK (DCon SKCoFun [AOne a0, AOne a1, AUnder (AOne a2)]) = KCoFun (fromDescTy a0) (fromDescTy a1) (fromDescK a2)
fromDescK _ = KType

-- | Left inverse of 'toDescTy'.
fromDescTy :: Tm4 SynTag -> Ty
fromDescTy (DVar VTy x) = TVar x
fromDescTy (DCon STMatchability []) = TMatchability
fromDescTy (DCon STMultiplicity []) = TMultiplicity
fromDescTy (DCon STMultOne []) = TMultOne
fromDescTy (DCon STMultMany []) = TMultMany
fromDescTy (DCon STMultMul [AOne a0, AOne a1]) = TMultMul (fromDescTy a0) (fromDescTy a1)
fromDescTy (DCon STHidden [AOne a0]) = THidden (fromDescE a0)
fromDescTy (DCon (STArr tm) [AOne a0, AOne a1, AOne a2, AOne a3]) = TArr tm (fromDescTy a0) (fromDescTy a1) (fromDescTy a2) (fromDescTy a3)
fromDescTy (DCon (STAll tm) [AOne a0, AOne a1, AUnder (AOne a2)]) = TAll tm (fromDescTy a0) (fromDescK a1) (fromDescTy a2)
fromDescTy (DCon (STExists a0) [AOne a1, AUnder (AOne a2)]) = TExists a0 (fromDescK a1) (fromDescTy a2)
fromDescTy (DCon (STPi tm a0) [AOne a1, AOne a2, AUnder (AOne a3)]) = TPi tm a0 (fromDescTy a1) (fromDescTy a2) (fromDescTy a3)
fromDescTy (DCon STCoArr [AOne a0, AOne a1, AUnder (AOne a2)]) = TCoArr (fromDescTy a0) (fromDescTy a1) (fromDescTy a2)
fromDescTy (DCon STCoArrR [AOne a0, AOne a1, AUnder (AOne a2)]) = TCoArrR (fromDescTy a0) (fromDescTy a1) (fromDescTy a2)
fromDescTy (DCon (STCon a0) []) = TCon a0
fromDescTy (DCon (STFam a0) [AMany a1]) = TFam a0 (fromDescTys a1)
fromDescTy (DCon (STPrim a0) []) = TPrim a0
fromDescTy (DCon STApp [AOne a0, AOne a1]) = TApp (fromDescTy a0) (fromDescTy a1)
fromDescTy (DCon STCast [AOne a0, AOne a1]) = TCast (fromDescTy a0) (fromDescKCo a1)
fromDescTy (DCon STCApp [AOne a0, AOne a1]) = TCApp (fromDescTy a0) (fromDescCo a1)
fromDescTy (DCon (STPro a0 a1) [AMany a2, AMany a3]) = TPro a0 a1 (fromDescTys a2) (fromDescTys a3)
fromDescTy (DCon STTm [AOne a0]) = TTm (fromDescE a0)
fromDescTy _ = TMatchability

-- | Left inverse of 'toDescCo'.
fromDescCo :: Tm4 SynTag -> Co
fromDescCo (DVar VCo x) = CoVar x
fromDescCo (DCon SCoRefl [AOne a0]) = CoRefl (fromDescTy a0)
fromDescCo (DCon SCoSym [AOne a0]) = CoSym (fromDescCo a0)
fromDescCo (DCon SCoTrans [AOne a0, AOne a1]) = CoTrans (fromDescCo a0) (fromDescCo a1)
fromDescCo (DCon (SCoCon a0) [AMany a1]) = CoCon a0 (fromDescCos a1)
fromDescCo (DCon (SCoFamily a0 a1) [AMany a2, AMany a3]) = CoFamily a0 a1 (fromDescTys a2) (fromDescTys a3)
fromDescCo (DCon (SCoFamilyCong a0) [AMany a1]) = CoFamilyCong a0 (fromDescCos a1)
fromDescCo (DCon SCoApp [AOne a0, AOne a1]) = CoApp (fromDescCo a0) (fromDescCo a1)
fromDescCo (DCon SCoCApp [AOne a0, AOne a1, AOne a2]) = CoCApp (fromDescCo a0) (fromDescCo a1) (fromDescCo a2)
fromDescCo (DCon SCoAppL [AOne a0]) = CoAppL (fromDescCo a0)
fromDescCo (DCon SCoAppR [AOne a0]) = CoAppR (fromDescCo a0)
fromDescCo (DCon (SCoPro a0 a1) [AMany a2, AMany a3]) = CoPro a0 a1 (fromDescTys a2) (fromDescCos a3)
fromDescCo (DCon SCoStep [AOne a0, AOne a1]) = CoStep (fromDescE a0) (fromDescE a1)
fromDescCo (DCon (SCoNth a0) [AOne a1]) = CoNth a0 (fromDescCo a1)
fromDescCo (DCon SCoCall [AOne a0, AMany a1]) = CoCall (fromDescE a0) (fromDescCos a1)
fromDescCo (DCon SCoCase [AOne a0, AOne a1, AOne a2, AMany a3]) = CoCase (fromDescTy a0) (fromDescCo a1) (fromDescCo a2) (fromDescCos a3)
fromDescCo (DCon SCoCaseR [AOne a0, AOne a1, AOne a2, AOne a3, AOne a4, AOne a5, AMany a6]) = CoCaseR (fromDescTy a0) (fromDescCo a1) (fromDescCo a2) (fromDescCo a3) (fromDescCo a4) (fromDescCo a5) (fromDescCos a6)
fromDescCo (DCon (SCoFieldR a0 a1) [AMany a2, AMany a3, AMany a4, AOne a5]) = CoFieldR a0 a1 (fromDescTys a2) (fromDescRArgs a3) (fromDescEs a4) (fromDescRCo a5)
fromDescCo (DCon SCoCoArrL [AOne a0]) = CoCoArrL (fromDescRCo a0)
fromDescCo (DCon SCoCoArrR [AOne a0]) = CoCoArrR (fromDescRCo a0)
fromDescCo (DCon SCoKindDom [AOne a0]) = CoKindDom (fromDescKCo a0)
fromDescCo (DCon SCoMultMul [AOne a0, AOne a1]) = CoMultMul (fromDescCo a0) (fromDescCo a1)
fromDescCo (DCon SCoSelMult [AOne a0]) = CoSelMult (fromDescCo a0)
fromDescCo (DCon SCoSelMultR [AOne a0]) = CoSelMultR (fromDescRCo a0)
fromDescCo (DCon (SCoArr tm) [AOne a0, AOne a1, AOne a2, AOne a3]) = CoArr tm (fromDescTy a0) (fromDescCo a1) (fromDescCo a2) (fromDescCo a3)
fromDescCo (DCon (SCoAll tm) [AOne a0, AOne a1, AUnder (AOne a2)]) = CoAll tm (fromDescTy a0) (fromDescK a1) (fromDescCo a2)
fromDescCo (DCon (SCoAllD tm) [AOne a0, AOne a1, AUnder (AOne a2)]) = CoAllD tm (fromDescCo a0) (fromDescKCo a1) (fromDescCo a2)
fromDescCo (DCon (SCoExists a0) [AOne a1]) = CoExists a0 (fromDescCo a1)
fromDescCo (DCon (SCoPi tm a0 a1) [AOne a2, AOne a3, AUnder (AOne a4)]) = CoPi tm a0 a1 (fromDescTy a2) (fromDescTy a3) (fromDescCo a4)
fromDescCo (DCon (SCoPiD tm a0 a1) [AOne a2, AOne a3, AUnder (AOne a4)]) = CoPiD tm a0 a1 (fromDescCo a2) (fromDescCo a3) (fromDescCo a4)
fromDescCo (DCon SCoCoArr [AOne a0, AOne a1, AUnder (AOne a2)]) = CoCoArr (fromDescCo a0) (fromDescCo a1) (fromDescCo a2)
fromDescCo (DCon SCoPiDom [AOne a0]) = CoPiDom (fromDescCo a0)
fromDescCo (DCon SCoDom [AOne a0]) = CoDom (fromDescCo a0)
fromDescCo (DCon SCoCod [AOne a0]) = CoCod (fromDescCo a0)
fromDescCo (DCon SCoInst [AOne a0, AOne a1]) = CoInst (fromDescCo a0) (fromDescCo a1)
fromDescCo (DCon SCoInstR [AOne a0, AOne a1]) = CoInstR (fromDescCo a0) (fromDescCo a1)
fromDescCo (DCon SCoCoInst [AOne a0, AOne a1, AOne a2]) = CoCoInst (fromDescCo a0) (fromDescCo a1) (fromDescCo a2)
fromDescCo (DCon SCoGRefl [AOne a0, AOne a1]) = CoGRefl (fromDescTy a0) (fromDescCo a1)
fromDescCo (DCon SCoGReflFun [AOne a0, AOne a1]) = CoGReflFun (fromDescTy a0) (fromDescKCo a1)
fromDescCo (DCon (SCoLam tm) [AOne a0, AOne a1, AUnder (AOne a2)]) = CoLam tm (fromDescTy a0) (fromDescCo a1) (fromDescCo a2)
fromDescCo (DCon (SCoLamR tm a0 a1) [AOne a2, AOne a3, AUnder (AOne a4)]) = CoLamR tm a0 a1 (fromDescTy a2) (fromDescCo a3) (fromDescCo a4)
fromDescCo (DCon (SCoTLam tm) [AOne a0, AUnder (AOne a1)]) = CoTLam tm (fromDescKCo a0) (fromDescCo a1)
fromDescCo (DCon SCoCoLam [AOne a0, AOne a1, AUnder (AOne a2)]) = CoCoLam (fromDescCo a0) (fromDescCo a1) (fromDescCo a2)
fromDescCo (DCon SCoFix [AOne a0, AUnder (AOne a1)]) = CoFix (fromDescCo a0) (fromDescCo a1)
fromDescCo (DCon SCoLet [AOne a0, AOne a1, AOne a2, AUnder (AOne a3)]) = CoLet (fromDescTy a0) (fromDescCo a1) (fromDescCo a2) (fromDescCo a3)
fromDescCo (DCon SCoAbsurd [AOne a0, AOne a1, AOne a2]) = CoAbsurd (fromDescCo a0) (fromDescCo a1) (fromDescCo a2)
fromDescCo _ = CoRefl TMatchability

-- | Left inverse of 'toDescKCo'.
fromDescKCo :: Tm4 SynTag -> KCo
fromDescKCo (DCon SKCoRefl [AOne a0]) = KCoRefl (fromDescK a0)
fromDescKCo (DCon SKCoSym [AOne a0]) = KCoSym (fromDescKCo a0)
fromDescKCo (DCon SKCoTrans [AOne a0, AOne a1]) = KCoTrans (fromDescKCo a0) (fromDescKCo a1)
fromDescKCo (DCon SKCoTy [AOne a0]) = KCoTy (fromDescCo a0)
fromDescKCo (DCon SKCoFunK [AOne a0, AOne a1, AUnder (AOne a2)]) = KCoFunK (fromDescCo a0) (fromDescKCo a1) (fromDescKCo a2)
fromDescKCo (DCon SKCoCoFun [AOne a0, AOne a1, AUnder (AOne a2)]) = KCoCoFun (fromDescCo a0) (fromDescCo a1) (fromDescKCo a2)
fromDescKCo (DCon SKCoAllDom [AOne a0]) = KCoAllDom (fromDescRCo a0)
fromDescKCo _ = KCoRefl KType

-- | Left inverse of 'toDescRCo'.
fromDescRCo :: Tm4 SynTag -> RCo
fromDescRCo (DVar VRCo x) = RCoVar x
fromDescRCo (DCon SRCoRefl [AOne a0]) = RCoRefl (fromDescTy a0)
fromDescRCo (DCon SRCoReplay [AOne a0, AOne a1, AOne a2, AOne a3]) = RCoReplay (fromDescTy a0) (fromDescTy a1) (fromDescE a2) (fromDescE a3)
fromDescRCo (DCon SRCoPackPush [AOne a0, AOne a1, AOne a2, AOne a3]) = RCoPackPush (fromDescTy a0) (fromDescTy a1) (fromDescE a2) (fromDescRCo a3)
fromDescRCo (DCon SRCoSym [AOne a0]) = RCoSym (fromDescRCo a0)
fromDescRCo (DCon SRCoTrans [AOne a0, AOne a1]) = RCoTrans (fromDescRCo a0) (fromDescRCo a1)
fromDescRCo (DCon SRCoSub [AOne a0]) = RCoSub (fromDescCo a0)
fromDescRCo (DCon (SRCoNew a0) [AMany a1]) = RCoNew a0 (fromDescTys a1)
fromDescRCo (DCon (SRCoArr tm) [AOne a0, AOne a1, AOne a2, AOne a3]) = RCoArr tm (fromDescTy a0) (fromDescCo a1) (fromDescRCo a2) (fromDescRCo a3)
fromDescRCo (DCon (SRCoAll tm) [AOne a0, AOne a1, AUnder (AOne a2)]) = RCoAll tm (fromDescTy a0) (fromDescK a1) (fromDescRCo a2)
fromDescRCo (DCon (SRCoAllD tm) [AOne a0, AOne a1, AUnder (AOne a2)]) = RCoAllD tm (fromDescCo a0) (fromDescKCo a1) (fromDescRCo a2)
fromDescRCo (DCon (SRCoExists a0) [AOne a1]) = RCoExists a0 (fromDescRCo a1)
fromDescRCo (DCon (SRCoPi tm a0 a1) [AOne a2, AOne a3, AUnder (AOne a4)]) = RCoPi tm a0 a1 (fromDescTy a2) (fromDescTy a3) (fromDescRCo a4)
fromDescRCo (DCon (SRCoPiD tm a0 a1) [AOne a2, AOne a3, AUnder (AOne a4)]) = RCoPiD tm a0 a1 (fromDescCo a2) (fromDescCo a3) (fromDescRCo a4)
fromDescRCo (DCon (SRCoCon a0) [AMany a1]) = RCoCon a0 (fromDescRArgs a1)
fromDescRCo (DCon SRCoApp [AOne a0, AOne a1]) = RCoApp (fromDescRCo a0) (fromDescCo a1)
fromDescRCo (DCon SRCoDom [AOne a0]) = RCoDom (fromDescRCo a0)
fromDescRCo (DCon SRCoCod [AOne a0]) = RCoCod (fromDescRCo a0)
fromDescRCo (DCon SRCoInst [AOne a0, AOne a1]) = RCoInst (fromDescRCo a0) (fromDescTy a1)
fromDescRCo (DCon SRCoInstK [AOne a0, AOne a1]) = RCoInstK (fromDescRCo a0) (fromDescTy a1)
fromDescRCo (DCon SRCoInstArr [AOne a0, AOne a1]) = RCoInstArr (fromDescRCo a0) (fromDescTy a1)
fromDescRCo (DCon SRCoFunDom [AOne a0]) = RCoFunDom (fromDescRCo a0)
fromDescRCo (DCon SRCoFunInst [AOne a0, AOne a1]) = RCoFunInst (fromDescRCo a0) (fromDescE a1)
fromDescRCo (DCon SRCoPiDom [AOne a0]) = RCoPiDom (fromDescRCo a0)
fromDescRCo (DCon SRCoInstR [AOne a0, AOne a1]) = RCoInstR (fromDescRCo a0) (fromDescE a1)
fromDescRCo (DCon SRCoCoInst [AOne a0, AOne a1]) = RCoCoInst (fromDescRCo a0) (fromDescCo a1)
fromDescRCo (DCon SRCoRCoArrL [AOne a0]) = RCoRCoArrL (fromDescRCo a0)
fromDescRCo (DCon SRCoRCoArrR [AOne a0]) = RCoRCoArrR (fromDescRCo a0)
fromDescRCo (DCon SRCoRCoInst [AOne a0, AOne a1]) = RCoRCoInst (fromDescRCo a0) (fromDescRCo a1)
fromDescRCo (DCon (SRCoField a0 a1) [AMany a2, AMany a3, AMany a4, AOne a5]) = RCoField a0 a1 (fromDescTys a2) (fromDescRArgs a3) (fromDescEs a4) (fromDescRCo a5)
fromDescRCo _ = RCoRefl TMatchability

-- | Left inverse of 'toDescRArg'.
fromDescRArg :: Tm4 SynTag -> RArg
fromDescRArg (DCon SRANom [AOne a0]) = RANom (fromDescCo a0)
fromDescRArg (DCon SRARep [AOne a0]) = RARep (fromDescRCo a0)
fromDescRArg (DCon SRAPhant [AOne a0, AOne a1]) = RAPhant (fromDescTy a0) (fromDescTy a1)
fromDescRArg _ = RAPhant TMatchability TMatchability

-- | Left inverse of 'toDescSubMultCo'.
fromDescSubMultCo :: Tm4 SynTag -> SubMultCo
fromDescSubMultCo (DCon SSMCoRefl [AOne a0]) = SMCoRefl (fromDescTy a0)
fromDescSubMultCo (DCon (SSMCoOne tm) [AOne a0, AOne a1, AOne a2, AOne a3]) = SMCoOne tm (fromDescTy a0) (fromDescTy a1) (fromDescTy a2) (fromDescTy a3)
fromDescSubMultCo (DCon (SSMCoArr tm) [AOne a0, AOne a1, AOne a2, AOne a3]) = SMCoArr tm (fromDescTy a0) (fromDescTy a1) (fromDescSubMultCo a2) (fromDescSubMultCo a3)
fromDescSubMultCo (DCon (SSMCoAll tm) [AOne a0, AOne a1, AUnder (AOne a2)]) = SMCoAll tm (fromDescTy a0) (fromDescK a1) (fromDescSubMultCo a2)
fromDescSubMultCo (DCon (SSMCoPi tm a0) [AOne a1, AOne a2, AUnder (AOne a3)]) = SMCoPi tm a0 (fromDescTy a1) (fromDescTy a2) (fromDescSubMultCo a3)
fromDescSubMultCo (DCon SSMCoTrans [AOne a0, AOne a1]) = SMCoTrans (fromDescSubMultCo a0) (fromDescSubMultCo a1)
fromDescSubMultCo _ = SMCoRefl TMatchability

-- | Left inverse of 'toDescE'.
fromDescE :: Tm4 SynTag -> Expr
fromDescE (DVar VEx x) = EVar x
fromDescE (DCon (SEMatch a0) []) = EMatch a0
fromDescE (DCon SEMultOne []) = EMultOne
fromDescE (DCon SEMultMany []) = EMultMany
fromDescE (DCon SEMultMul [AOne a0, AOne a1]) = EMultMul (fromDescE a0) (fromDescE a1)
fromDescE (DCon (SELam tm) [AOne a0, AOne a1, AUnder (AOne a2)]) = ELam tm (fromDescTy a0) (fromDescTy a1) (fromDescE a2)
fromDescE (DCon (SELamR tm a0) [AOne a1, AOne a2, AUnder (AOne a3)]) = ELamR tm a0 (fromDescTy a1) (fromDescTy a2) (fromDescE a3)
fromDescE (DCon SEApp [AOne a0, AOne a1]) = EApp (fromDescE a0) (fromDescE a1)
fromDescE (DCon (SETLam tm) [AOne a0, AUnder (AOne a1)]) = ETLam tm (fromDescK a0) (fromDescE a1)
fromDescE (DCon SETApp [AOne a0, AOne a1]) = ETApp (fromDescE a0) (fromDescTy a1)
fromDescE (DCon SECoLam [AOne a0, AOne a1, AUnder (AOne a2)]) = ECoLam (fromDescTy a0) (fromDescTy a1) (fromDescE a2)
fromDescE (DCon SECoLamR [AOne a0, AOne a1, AUnder (AOne a2)]) = ECoLamR (fromDescTy a0) (fromDescTy a1) (fromDescE a2)
fromDescE (DCon SEPack [AOne a0, AOne a1, AOne a2]) = EPack (fromDescTy a0) (fromDescTy a1) (fromDescE a2)
fromDescE (DCon SEUnpack [AOne a0, AOne a1, AOne a2, AOne a3, AUnder (AUnder (AOne a4))]) = EUnpack (fromDescTy a0) (fromDescTy a1) (fromDescE a2) (fromDescTy a3) (fromDescE a4)
fromDescE (DCon SEObservedCase [AOne a0, AOne a1, AOne a2, AOne a3, AUnder (AUnder (AMany a4))]) = EObservedCase (fromDescTy a0) (fromDescE a1) (fromDescE a2) (fromDescTy a3) (fromDescEs a4)
fromDescE (DCon SEObservedField [AOne a0, AOne a1, AOne a2]) = EObservedField (fromDescTy a0) (fromDescE a1) (fromDescE a2)
fromDescE (DCon SEPrivateField [AOne a0, AOne a1, AOne a2]) = EPrivateField (fromDescTy a0) (fromDescE a1) (fromDescE a2)
fromDescE (DCon SEUnpackNested [AOne a0, AOne a1, AOne a2, AUnder (AUnder (AMany a3))]) = EUnpackNested (fromDescTy a0) (fromDescE a1) (fromDescTy a2) (fromDescEs a3)
fromDescE (DCon SEUnpackCase [AOne a0, AOne a1, AOne a2, AUnder (AMany a3)]) = EUnpackCase (fromDescTy a0) (fromDescE a1) (fromDescTy a2) (fromDescEs a3)
fromDescE (DCon SEUnpackPack [AOne a0, AOne a1, AOne a2, AOne a3, AUnder (AUnder (AOne a4))]) = EUnpackPack (fromDescTy a0) (fromDescTy a1) (fromDescTy a2) (fromDescE a3) (fromDescE a4)
fromDescE (DCon SECoApp [AOne a0, AOne a1]) = ECoApp (fromDescE a0) (fromDescCo a1)
fromDescE (DCon SECoAppR [AOne a0, AOne a1]) = ECoAppR (fromDescE a0) (fromDescRCo a1)
fromDescE (DCon SECast [AOne a0, AOne a1]) = ECast (fromDescE a0) (fromDescCo a1)
fromDescE (DCon SECastR [AOne a0, AOne a1]) = ECastR (fromDescE a0) (fromDescRCo a1)
fromDescE (DCon SESubMult [AOne a0, AOne a1]) = ESubMult (fromDescE a0) (fromDescSubMultCo a1)
fromDescE (DCon (SECon a0 a1 a3) [AMany a2, AMany a4, AMany a5, AMany a6]) = ECon a0 a1 (fromDescTys a2) a3 (fromDescTys a4) (fromDescRArgs a5) (fromDescEs a6)
fromDescE (DCon (SECaseLit a2) [AOne a0, AOne a1, AUnder (AMany a3), AUnder (AOne a4)]) = ECaseLit (fromDescE a0) (fromDescTy a1) a2 (fromDescEs a3) (fromDescE a4)
fromDescE (DCon SECase [AOne a0, AOne a1, AOne a2, AMany a3]) = ECase (fromDescTy a0) (fromDescE a1) (fromDescTy a2) (fromDescEs a3)
fromDescE (DCon SECaseMatch [AOne a0, AOne a1, AOne a2, AOne a3]) = ECaseMatch (fromDescE a0) (fromDescTy a1) (fromDescE a2) (fromDescE a3)
fromDescE (DCon SECaseR [AOne a0, AOne a1, AOne a2, AOne a3, AOne a4, AMany a5]) = ECaseR (fromDescTy a0) (fromDescTy a1) (fromDescE a2) (fromDescCo a3) (fromDescTy a4) (fromDescEs a5)
fromDescE (DCon SELet [AOne a0, AOne a1, AOne a2, AUnder (AOne a3)]) = ELet (fromDescTy a0) (fromDescTy a1) (fromDescE a2) (fromDescE a3)
fromDescE (DCon SEFix [AOne a0, AUnder (AOne a1)]) = EFix (fromDescTy a0) (fromDescE a1)
fromDescE (DCon (SELit a0) []) = ELit a0
fromDescE (DCon SETy [AOne a0]) = ETy (fromDescTy a0)
fromDescE (DCon SEAbsurd [AOne a0, AOne a1]) = EAbsurd (fromDescTy a0) (fromDescCo a1)
fromDescE _ = EMatch Matchable

-- | Left inverse of 'toDescTys'.
fromDescTys :: List (Tm4 SynTag) -> List Ty
fromDescTys [] = []
fromDescTys (x : xs) = fromDescTy x : fromDescTys xs

-- | Left inverse of 'toDescCos'.
fromDescCos :: List (Tm4 SynTag) -> List Co
fromDescCos [] = []
fromDescCos (x : xs) = fromDescCo x : fromDescCos xs

-- | Left inverse of 'toDescRArgs'.
fromDescRArgs :: List (Tm4 SynTag) -> List RArg
fromDescRArgs [] = []
fromDescRArgs (x : xs) = fromDescRArg x : fromDescRArgs xs

-- | Left inverse of 'toDescEs'.
fromDescEs :: List (Tm4 SynTag) -> List Expr
fromDescEs [] = []
fromDescEs (x : xs) = fromDescE x : fromDescEs xs

-- | Left-inverse identity for 'Kind'.
fromToK :: foreach (t :: Kind) -> fromDescK (toDescK t) :~: t
fromToK KType = Refl
fromToK (KUnboxed _) = Refl
fromToK (KTy a0) = case fromToTy a0 of Refl -> Refl
fromToK (KFun a0 a1 a2) = case fromToTy a0 of Refl -> case fromToK a1 of Refl -> case fromToK a2 of Refl -> Refl
fromToK (KCoFun a0 a1 a2) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToK a2 of Refl -> Refl

-- | Injectivity of 'toDescK'.
toDescKInj :: foreach (a :: Kind) (b :: Kind) -> toDescK a :~: toDescK b -> a :~: b
toDescKInj a b eq = case fromToK a of
    Refl -> case fromToK b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'Ty'.
fromToTy :: foreach (t :: Ty) -> fromDescTy (toDescTy t) :~: t
fromToTy (TVar _) = Refl
fromToTy TMatchability = Refl
fromToTy TMultiplicity = Refl
fromToTy TMultOne = Refl
fromToTy TMultMany = Refl
fromToTy (TMultMul a0 a1) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> Refl
fromToTy (THidden a0) = case fromToE a0 of Refl -> Refl
fromToTy (TArr _ a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToTy a2 of Refl -> case fromToTy a3 of Refl -> Refl
fromToTy (TAll _ a0 a1 a2) = case fromToTy a0 of Refl -> case fromToK a1 of Refl -> case fromToTy a2 of Refl -> Refl
fromToTy (TExists _ a1 a2) = case fromToK a1 of Refl -> case fromToTy a2 of Refl -> Refl
fromToTy (TPi _ _ a1 a2 a3) = case fromToTy a1 of Refl -> case fromToTy a2 of Refl -> case fromToTy a3 of Refl -> Refl
fromToTy (TCoArr a0 a1 a2) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToTy a2 of Refl -> Refl
fromToTy (TCoArrR a0 a1 a2) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToTy a2 of Refl -> Refl
fromToTy (TCon _) = Refl
fromToTy (TFam _ a1) = case fromToTys a1 of Refl -> Refl
fromToTy (TPrim _) = Refl
fromToTy (TApp a0 a1) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> Refl
fromToTy (TCast a0 a1) = case fromToTy a0 of Refl -> case fromToKCo a1 of Refl -> Refl
fromToTy (TCApp a0 a1) = case fromToTy a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToTy (TPro _ _ a2 a3) = case fromToTys a2 of Refl -> case fromToTys a3 of Refl -> Refl
fromToTy (TTm a0) = case fromToE a0 of Refl -> Refl

-- | Injectivity of 'toDescTy'.
toDescTyInj :: foreach (a :: Ty) (b :: Ty) -> toDescTy a :~: toDescTy b -> a :~: b
toDescTyInj a b eq = case fromToTy a of
    Refl -> case fromToTy b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'Co'.
fromToCo :: foreach (t :: Co) -> fromDescCo (toDescCo t) :~: t
fromToCo (CoVar _) = Refl
fromToCo (CoRefl a0) = case fromToTy a0 of Refl -> Refl
fromToCo (CoSym a0) = case fromToCo a0 of Refl -> Refl
fromToCo (CoTrans a0 a1) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToCo (CoCon _ a1) = case fromToCos a1 of Refl -> Refl
fromToCo (CoFamily _ _ a2 a3) = case fromToTys a2 of Refl -> case fromToTys a3 of Refl -> Refl
fromToCo (CoFamilyCong _ a1) = case fromToCos a1 of Refl -> Refl
fromToCo (CoApp a0 a1) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToCo (CoCApp a0 a1 a2) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> case fromToCo a2 of Refl -> Refl
fromToCo (CoAppL a0) = case fromToCo a0 of Refl -> Refl
fromToCo (CoAppR a0) = case fromToCo a0 of Refl -> Refl
fromToCo (CoPro _ _ a2 a3) = case fromToTys a2 of Refl -> case fromToCos a3 of Refl -> Refl
fromToCo (CoStep a0 a1) = case fromToE a0 of Refl -> case fromToE a1 of Refl -> Refl
fromToCo (CoNth _ a1) = case fromToCo a1 of Refl -> Refl
fromToCo (CoCall a0 a1) = case fromToE a0 of Refl -> case fromToCos a1 of Refl -> Refl
fromToCo (CoCase a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToCo a1 of Refl -> case fromToCo a2 of Refl -> case fromToCos a3 of Refl -> Refl
fromToCo (CoCaseR a0 a1 a2 a3 a4 a5 a6) = case fromToTy a0 of Refl -> case fromToCo a1 of Refl -> case fromToCo a2 of Refl -> case fromToCo a3 of Refl -> case fromToCo a4 of Refl -> case fromToCo a5 of Refl -> case fromToCos a6 of Refl -> Refl
fromToCo (CoFieldR _ _ a2 a3 a4 a5) = case fromToTys a2 of Refl -> case fromToRArgs a3 of Refl -> case fromToEs a4 of Refl -> case fromToRCo a5 of Refl -> Refl
fromToCo (CoCoArrL a0) = case fromToRCo a0 of Refl -> Refl
fromToCo (CoCoArrR a0) = case fromToRCo a0 of Refl -> Refl
fromToCo (CoKindDom a0) = case fromToKCo a0 of Refl -> Refl
fromToCo (CoMultMul a0 a1) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToCo (CoSelMult a0) = case fromToCo a0 of Refl -> Refl
fromToCo (CoSelMultR a0) = case fromToRCo a0 of Refl -> Refl
fromToCo (CoArr _ a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToCo a1 of Refl -> case fromToCo a2 of Refl -> case fromToCo a3 of Refl -> Refl
fromToCo (CoAll _ a0 a1 a2) = case fromToTy a0 of Refl -> case fromToK a1 of Refl -> case fromToCo a2 of Refl -> Refl
fromToCo (CoAllD _ a0 a1 a2) = case fromToCo a0 of Refl -> case fromToKCo a1 of Refl -> case fromToCo a2 of Refl -> Refl
fromToCo (CoExists _ a1) = case fromToCo a1 of Refl -> Refl
fromToCo (CoPi _ _ _ a2 a3 a4) = case fromToTy a2 of Refl -> case fromToTy a3 of Refl -> case fromToCo a4 of Refl -> Refl
fromToCo (CoPiD _ _ _ a2 a3 a4) = case fromToCo a2 of Refl -> case fromToCo a3 of Refl -> case fromToCo a4 of Refl -> Refl
fromToCo (CoCoArr a0 a1 a2) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> case fromToCo a2 of Refl -> Refl
fromToCo (CoPiDom a0) = case fromToCo a0 of Refl -> Refl
fromToCo (CoDom a0) = case fromToCo a0 of Refl -> Refl
fromToCo (CoCod a0) = case fromToCo a0 of Refl -> Refl
fromToCo (CoInst a0 a1) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToCo (CoInstR a0 a1) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToCo (CoCoInst a0 a1 a2) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> case fromToCo a2 of Refl -> Refl
fromToCo (CoGRefl a0 a1) = case fromToTy a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToCo (CoGReflFun a0 a1) = case fromToTy a0 of Refl -> case fromToKCo a1 of Refl -> Refl
fromToCo (CoLam _ a0 a1 a2) = case fromToTy a0 of Refl -> case fromToCo a1 of Refl -> case fromToCo a2 of Refl -> Refl
fromToCo (CoLamR _ _ _ a2 a3 a4) = case fromToTy a2 of Refl -> case fromToCo a3 of Refl -> case fromToCo a4 of Refl -> Refl
fromToCo (CoTLam _ a0 a1) = case fromToKCo a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToCo (CoCoLam a0 a1 a2) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> case fromToCo a2 of Refl -> Refl
fromToCo (CoFix a0 a1) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToCo (CoLet a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToCo a1 of Refl -> case fromToCo a2 of Refl -> case fromToCo a3 of Refl -> Refl
fromToCo (CoAbsurd a0 a1 a2) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> case fromToCo a2 of Refl -> Refl

-- | Injectivity of 'toDescCo'.
toDescCoInj :: foreach (a :: Co) (b :: Co) -> toDescCo a :~: toDescCo b -> a :~: b
toDescCoInj a b eq = case fromToCo a of
    Refl -> case fromToCo b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'KCo'.
fromToKCo :: foreach (t :: KCo) -> fromDescKCo (toDescKCo t) :~: t
fromToKCo (KCoRefl a0) = case fromToK a0 of Refl -> Refl
fromToKCo (KCoSym a0) = case fromToKCo a0 of Refl -> Refl
fromToKCo (KCoTrans a0 a1) = case fromToKCo a0 of Refl -> case fromToKCo a1 of Refl -> Refl
fromToKCo (KCoTy a0) = case fromToCo a0 of Refl -> Refl
fromToKCo (KCoFunK a0 a1 a2) = case fromToCo a0 of Refl -> case fromToKCo a1 of Refl -> case fromToKCo a2 of Refl -> Refl
fromToKCo (KCoCoFun a0 a1 a2) = case fromToCo a0 of Refl -> case fromToCo a1 of Refl -> case fromToKCo a2 of Refl -> Refl
fromToKCo (KCoAllDom a0) = case fromToRCo a0 of Refl -> Refl

-- | Injectivity of 'toDescKCo'.
toDescKCoInj :: foreach (a :: KCo) (b :: KCo) -> toDescKCo a :~: toDescKCo b -> a :~: b
toDescKCoInj a b eq = case fromToKCo a of
    Refl -> case fromToKCo b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'RCo'.
fromToRCo :: foreach (t :: RCo) -> fromDescRCo (toDescRCo t) :~: t
fromToRCo (RCoVar _) = Refl
fromToRCo (RCoRefl a0) = case fromToTy a0 of Refl -> Refl
fromToRCo (RCoReplay a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToE a2 of Refl -> case fromToE a3 of Refl -> Refl
fromToRCo (RCoPackPush a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToE a2 of Refl -> case fromToRCo a3 of Refl -> Refl
fromToRCo (RCoSym a0) = case fromToRCo a0 of Refl -> Refl
fromToRCo (RCoTrans a0 a1) = case fromToRCo a0 of Refl -> case fromToRCo a1 of Refl -> Refl
fromToRCo (RCoSub a0) = case fromToCo a0 of Refl -> Refl
fromToRCo (RCoNew _ a1) = case fromToTys a1 of Refl -> Refl
fromToRCo (RCoArr _ a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToCo a1 of Refl -> case fromToRCo a2 of Refl -> case fromToRCo a3 of Refl -> Refl
fromToRCo (RCoAll _ a0 a1 a2) = case fromToTy a0 of Refl -> case fromToK a1 of Refl -> case fromToRCo a2 of Refl -> Refl
fromToRCo (RCoAllD _ a0 a1 a2) = case fromToCo a0 of Refl -> case fromToKCo a1 of Refl -> case fromToRCo a2 of Refl -> Refl
fromToRCo (RCoExists _ a1) = case fromToRCo a1 of Refl -> Refl
fromToRCo (RCoPi _ _ _ a2 a3 a4) = case fromToTy a2 of Refl -> case fromToTy a3 of Refl -> case fromToRCo a4 of Refl -> Refl
fromToRCo (RCoPiD _ _ _ a2 a3 a4) = case fromToCo a2 of Refl -> case fromToCo a3 of Refl -> case fromToRCo a4 of Refl -> Refl
fromToRCo (RCoCon _ a1) = case fromToRArgs a1 of Refl -> Refl
fromToRCo (RCoApp a0 a1) = case fromToRCo a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToRCo (RCoDom a0) = case fromToRCo a0 of Refl -> Refl
fromToRCo (RCoCod a0) = case fromToRCo a0 of Refl -> Refl
fromToRCo (RCoInst a0 a1) = case fromToRCo a0 of Refl -> case fromToTy a1 of Refl -> Refl
fromToRCo (RCoInstK a0 a1) = case fromToRCo a0 of Refl -> case fromToTy a1 of Refl -> Refl
fromToRCo (RCoInstArr a0 a1) = case fromToRCo a0 of Refl -> case fromToTy a1 of Refl -> Refl
fromToRCo (RCoFunDom a0) = case fromToRCo a0 of Refl -> Refl
fromToRCo (RCoFunInst a0 a1) = case fromToRCo a0 of Refl -> case fromToE a1 of Refl -> Refl
fromToRCo (RCoPiDom a0) = case fromToRCo a0 of Refl -> Refl
fromToRCo (RCoInstR a0 a1) = case fromToRCo a0 of Refl -> case fromToE a1 of Refl -> Refl
fromToRCo (RCoCoInst a0 a1) = case fromToRCo a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToRCo (RCoRCoArrL a0) = case fromToRCo a0 of Refl -> Refl
fromToRCo (RCoRCoArrR a0) = case fromToRCo a0 of Refl -> Refl
fromToRCo (RCoRCoInst a0 a1) = case fromToRCo a0 of Refl -> case fromToRCo a1 of Refl -> Refl
fromToRCo (RCoField _ _ a2 a3 a4 a5) = case fromToTys a2 of Refl -> case fromToRArgs a3 of Refl -> case fromToEs a4 of Refl -> case fromToRCo a5 of Refl -> Refl

-- | Injectivity of 'toDescRCo'.
toDescRCoInj :: foreach (a :: RCo) (b :: RCo) -> toDescRCo a :~: toDescRCo b -> a :~: b
toDescRCoInj a b eq = case fromToRCo a of
    Refl -> case fromToRCo b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'RArg'.
fromToRArg :: foreach (t :: RArg) -> fromDescRArg (toDescRArg t) :~: t
fromToRArg (RANom a0) = case fromToCo a0 of Refl -> Refl
fromToRArg (RARep a0) = case fromToRCo a0 of Refl -> Refl
fromToRArg (RAPhant a0 a1) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> Refl

-- | Injectivity of 'toDescRArg'.
toDescRArgInj :: foreach (a :: RArg) (b :: RArg) -> toDescRArg a :~: toDescRArg b -> a :~: b
toDescRArgInj a b eq = case fromToRArg a of
    Refl -> case fromToRArg b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'SubMultCo'.
fromToSubMultCo :: foreach (t :: SubMultCo) -> fromDescSubMultCo (toDescSubMultCo t) :~: t
fromToSubMultCo (SMCoRefl a0) = case fromToTy a0 of Refl -> Refl
fromToSubMultCo (SMCoOne _ a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToTy a2 of Refl -> case fromToTy a3 of Refl -> Refl
fromToSubMultCo (SMCoArr _ a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToSubMultCo a2 of Refl -> case fromToSubMultCo a3 of Refl -> Refl
fromToSubMultCo (SMCoAll _ a0 a1 a2) = case fromToTy a0 of Refl -> case fromToK a1 of Refl -> case fromToSubMultCo a2 of Refl -> Refl
fromToSubMultCo (SMCoPi _ _ a1 a2 a3) = case fromToTy a1 of Refl -> case fromToTy a2 of Refl -> case fromToSubMultCo a3 of Refl -> Refl
fromToSubMultCo (SMCoTrans a0 a1) = case fromToSubMultCo a0 of Refl -> case fromToSubMultCo a1 of Refl -> Refl

-- | Injectivity of 'toDescSubMultCo'.
toDescSubMultCoInj :: foreach (a :: SubMultCo) (b :: SubMultCo) -> toDescSubMultCo a :~: toDescSubMultCo b -> a :~: b
toDescSubMultCoInj a b eq = case fromToSubMultCo a of
    Refl -> case fromToSubMultCo b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'Expr'.
fromToE :: foreach (t :: Expr) -> fromDescE (toDescE t) :~: t
fromToE (EVar _) = Refl
fromToE (EMatch _) = Refl
fromToE EMultOne = Refl
fromToE EMultMany = Refl
fromToE (EMultMul a0 a1) = case fromToE a0 of Refl -> case fromToE a1 of Refl -> Refl
fromToE (ELam _ a0 a1 a2) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToE a2 of Refl -> Refl
fromToE (ELamR _ _ a1 a2 a3) = case fromToTy a1 of Refl -> case fromToTy a2 of Refl -> case fromToE a3 of Refl -> Refl
fromToE (EApp a0 a1) = case fromToE a0 of Refl -> case fromToE a1 of Refl -> Refl
fromToE (ETLam _ a0 a1) = case fromToK a0 of Refl -> case fromToE a1 of Refl -> Refl
fromToE (ETApp a0 a1) = case fromToE a0 of Refl -> case fromToTy a1 of Refl -> Refl
fromToE (ECoLam a0 a1 a2) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToE a2 of Refl -> Refl
fromToE (ECoLamR a0 a1 a2) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToE a2 of Refl -> Refl
fromToE (EPack a0 a1 a2) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToE a2 of Refl -> Refl
fromToE (EUnpack a0 a1 a2 a3 a4) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToE a2 of Refl -> case fromToTy a3 of Refl -> case fromToE a4 of Refl -> Refl
fromToE (EObservedCase a0 a1 a2 a3 a4) = case fromToTy a0 of Refl -> case fromToE a1 of Refl -> case fromToE a2 of Refl -> case fromToTy a3 of Refl -> case fromToEs a4 of Refl -> Refl
fromToE (EObservedField a0 a1 a2) = case fromToTy a0 of Refl -> case fromToE a1 of Refl -> case fromToE a2 of Refl -> Refl
fromToE (EPrivateField a0 a1 a2) = case fromToTy a0 of Refl -> case fromToE a1 of Refl -> case fromToE a2 of Refl -> Refl
fromToE (EUnpackNested a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToE a1 of Refl -> case fromToTy a2 of Refl -> case fromToEs a3 of Refl -> Refl
fromToE (EUnpackCase a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToE a1 of Refl -> case fromToTy a2 of Refl -> case fromToEs a3 of Refl -> Refl
fromToE (EUnpackPack a0 a1 a2 a3 a4) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToTy a2 of Refl -> case fromToE a3 of Refl -> case fromToE a4 of Refl -> Refl
fromToE (ECoApp a0 a1) = case fromToE a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToE (ECoAppR a0 a1) = case fromToE a0 of Refl -> case fromToRCo a1 of Refl -> Refl
fromToE (ECast a0 a1) = case fromToE a0 of Refl -> case fromToCo a1 of Refl -> Refl
fromToE (ECastR a0 a1) = case fromToE a0 of Refl -> case fromToRCo a1 of Refl -> Refl
fromToE (ESubMult a0 a1) = case fromToE a0 of Refl -> case fromToSubMultCo a1 of Refl -> Refl
fromToE (ECon _ _ a2 _ a4 a5 a6) = case fromToTys a2 of Refl -> case fromToTys a4 of Refl -> case fromToRArgs a5 of Refl -> case fromToEs a6 of Refl -> Refl
fromToE (ECaseLit a0 a1 _ a3 a4) = case fromToE a0 of Refl -> case fromToTy a1 of Refl -> case fromToEs a3 of Refl -> case fromToE a4 of Refl -> Refl
fromToE (ECase a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToE a1 of Refl -> case fromToTy a2 of Refl -> case fromToEs a3 of Refl -> Refl
fromToE (ECaseMatch a0 a1 a2 a3) = case fromToE a0 of Refl -> case fromToTy a1 of Refl -> case fromToE a2 of Refl -> case fromToE a3 of Refl -> Refl
fromToE (ECaseR a0 a1 a2 a3 a4 a5) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToE a2 of Refl -> case fromToCo a3 of Refl -> case fromToTy a4 of Refl -> case fromToEs a5 of Refl -> Refl
fromToE (ELet a0 a1 a2 a3) = case fromToTy a0 of Refl -> case fromToTy a1 of Refl -> case fromToE a2 of Refl -> case fromToE a3 of Refl -> Refl
fromToE (EFix a0 a1) = case fromToTy a0 of Refl -> case fromToE a1 of Refl -> Refl
fromToE (ELit _) = Refl
fromToE (ETy a0) = case fromToTy a0 of Refl -> Refl
fromToE (EAbsurd a0 a1) = case fromToTy a0 of Refl -> case fromToCo a1 of Refl -> Refl

-- | Injectivity of 'toDescE'.
toDescEInj :: foreach (a :: Expr) (b :: Expr) -> toDescE a :~: toDescE b -> a :~: b
toDescEInj a b eq = case fromToE a of
    Refl -> case fromToE b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'List Ty'.
fromToTys :: foreach (ts :: List Ty) -> fromDescTys (toDescTys ts) :~: ts
fromToTys [] = Refl
fromToTys (x : xs) = case fromToTy x of Refl -> case fromToTys xs of Refl -> Refl

-- | Injectivity of 'toDescTys'.
toDescTysInj :: foreach (a :: List Ty) (b :: List Ty) -> toDescTys a :~: toDescTys b -> a :~: b
toDescTysInj a b eq = case fromToTys a of
    Refl -> case fromToTys b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'List Co'.
fromToCos :: foreach (ts :: List Co) -> fromDescCos (toDescCos ts) :~: ts
fromToCos [] = Refl
fromToCos (x : xs) = case fromToCo x of Refl -> case fromToCos xs of Refl -> Refl

-- | Injectivity of 'toDescCos'.
toDescCosInj :: foreach (a :: List Co) (b :: List Co) -> toDescCos a :~: toDescCos b -> a :~: b
toDescCosInj a b eq = case fromToCos a of
    Refl -> case fromToCos b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'List RArg'.
fromToRArgs :: foreach (ts :: List RArg) -> fromDescRArgs (toDescRArgs ts) :~: ts
fromToRArgs [] = Refl
fromToRArgs (x : xs) = case fromToRArg x of Refl -> case fromToRArgs xs of Refl -> Refl

-- | Injectivity of 'toDescRArgs'.
toDescRArgsInj :: foreach (a :: List RArg) (b :: List RArg) -> toDescRArgs a :~: toDescRArgs b -> a :~: b
toDescRArgsInj a b eq = case fromToRArgs a of
    Refl -> case fromToRArgs b of
        Refl -> case eq of Refl -> Refl

-- | Left-inverse identity for 'List Expr'.
fromToEs :: foreach (ts :: List Expr) -> fromDescEs (toDescEs ts) :~: ts
fromToEs [] = Refl
fromToEs (x : xs) = case fromToE x of Refl -> case fromToEs xs of Refl -> Refl

-- | Injectivity of 'toDescEs'.
toDescEsInj :: foreach (a :: List Expr) (b :: List Expr) -> toDescEs a :~: toDescEs b -> a :~: b
toDescEsInj a b eq = case fromToEs a of
    Refl -> case fromToEs b of
        Refl -> case eq of Refl -> Refl

-- | Variable lookup for parameter substitution on 'Tm4'.
substParamsVar4 :: VarSort -> Nat -> List Arg -> Nat -> Tm4 SynTag
substParamsVar4 VTy _ ts x = toDescTy (argTy (argAt ts x))
substParamsVar4 VCo d ts x = toDescCo (coVarBelow d ts x)
substParamsVar4 VRCo d ts x = toDescRCo (rcoVarBelow d ts x)
substParamsVar4 VEx _ ts x = toDescE (unreflect (argTy (argAt ts x)))

-- | Generic parameter substitution on 'Tm4'.
substParamsTm4 :: Nat -> List Arg -> Tm4 SynTag -> Tm4 SynTag
substParamsTm4 d ts (DVar v x) = substParamsVar4 v d ts x
substParamsTm4 d ts (DCon tag args) = DCon tag (substParamsArgs4 d ts args)

-- | 'substParamsTm4' on a list of terms.
substParamsTms4 :: Nat -> List Arg -> List (Tm4 SynTag) -> List (Tm4 SynTag)
substParamsTms4 _ _ [] = []
substParamsTms4 d ts (t : us) = substParamsTm4 d ts t : substParamsTms4 d ts us

-- | 'substParamsTm4' on one constructor field.
substParamsArg4 :: Nat -> List Arg -> Arg4 SynTag -> Arg4 SynTag
substParamsArg4 d ts (AOne t) = AOne (substParamsTm4 d ts t)
substParamsArg4 d ts (AMany us) = AMany (substParamsTms4 d ts us)
substParamsArg4 d ts (AUnder a) = AUnder (substParamsArg4 (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) a)

-- | 'substParamsArg4' on a list of constructor fields.
substParamsArgs4 :: Nat -> List Arg -> List (Arg4 SynTag) -> List (Arg4 SynTag)
substParamsArgs4 _ _ [] = []
substParamsArgs4 d ts (a : as) = substParamsArg4 d ts a : substParamsArgs4 d ts as

-- | Shift a 'Repl4' @n@ times at cutoff @Zero@.
shiftRepl4N :: Nat -> Repl4 SynTag -> Repl4 SynTag
shiftRepl4N Zero s = s
shiftRepl4N (Succ n) s = shiftRepl4 Zero (shiftRepl4N n s)

-- | Iterated single-variable substitution on 'Tm4'.
iterSubstTm4 :: Nat -> List Arg -> Tm4 SynTag -> Tm4 SynTag
iterSubstTm4 _ [] t = t
iterSubstTm4 c (u : us) t = substTm4 c (shiftRepl4N c (toDescRepl (argRepl u))) (iterSubstTm4 (Succ c) us t)

-- | 'iterSubstTm4' on a list of terms.
iterSubstTms4 :: Nat -> List Arg -> List (Tm4 SynTag) -> List (Tm4 SynTag)
iterSubstTms4 _ [] ts = ts
iterSubstTms4 c (u : us) ts = substTms4 c (shiftRepl4N c (toDescRepl (argRepl u))) (iterSubstTms4 (Succ c) us ts)

-- | 'iterSubstTm4' on one constructor field.
iterSubstArg4 :: Nat -> List Arg -> Arg4 SynTag -> Arg4 SynTag
iterSubstArg4 _ [] a = a
iterSubstArg4 c (u : us) a = substArg4 c (shiftRepl4N c (toDescRepl (argRepl u))) (iterSubstArg4 (Succ c) us a)

-- | 'iterSubstArg4' on a list of constructor fields.
iterSubstArgs4 :: Nat -> List Arg -> List (Arg4 SynTag) -> List (Arg4 SynTag)
iterSubstArgs4 _ [] as = as
iterSubstArgs4 c (u : us) as = substArgs4 c (shiftRepl4N c (toDescRepl (argRepl u))) (iterSubstArgs4 (Succ c) us as)
