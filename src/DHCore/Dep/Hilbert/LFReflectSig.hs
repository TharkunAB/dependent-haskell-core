{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The Dependent Core LF signature ('coreSig') defining all relational
meta-operation rules ('MetaRule'), Core typing/kinding/coercion rules
('JudgeRule'), and per-declaration signature lookup axioms ('sigDeclAxioms').

All rules are first-order Edinburgh LF constant declarations checked by the
generic ~80-line 'DHCore.Dep.Hilbert.LFDagSyntax.checkLFDag' verifier.
-}
module DHCore.Dep.Hilbert.LFReflectSig (
    piSorts (..),
    MetaRule (..),
    metaRulesAt,
    allMetaRules,
    metaRuleFam (..),
    JudgeRule (..),
    judgeRulesAt,
    allJudgeRules,
    judgeRuleFam (..),
    mapSynFams (..),
    mapMetaFams (..),
    mapJudgeFams (..),
    appendFams (..),
    sigDeclAxioms (..),
) where

import DHCore.Dep.Hilbert.LFReflectSyntax
import DHCore.Dep.Hilbert.LFSyntax (LFFam (..), LFObj (..), LFSig (..))
import DHCore.Dep.Sig (Decl (..), Sig)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | Wrap a family under a list of non-dependent syntax-sort Pi binders.
piSorts :: List CoreFam -> LFFam -> LFFam
piSorts [] body = body
piSorts (f : fs) body = LFPi (famCon f) (piSorts fs body)

--------------------------------------------------------------------------------
-- Relational meta-operation rules (reflected to exact :~: equalities)
--------------------------------------------------------------------------------

-- | Pure first-order LF rules witnessing Core meta-operations.
data MetaRule
    = -- shiftVar (3)
      MShiftVarZero
    | MShiftVarSuccZero
    | MShiftVarSuccSucc
    | -- thick (5)
      MThickZeroZero
    | MThickZeroSucc
    | MThickSuccZero
    | MThickSuccSuccJust
    | MThickSuccSuccNothing
    | -- shiftKind (3)
      MShiftKindType
    | MShiftKindTy
    | MShiftKindFun
    | -- shiftTy (11)
      MShiftTyMatchability
    | MShiftTyVar
    | MShiftTyArr
    | MShiftTyAll
    | MShiftTyPi
    | MShiftTyCoArr
    | MShiftTyCoArrR
    | MShiftTyCon
    | MShiftTyApp
    | MShiftTyPro
    | MShiftTyTm
    | -- shiftTys (2)
      MShiftTysNil
    | MShiftTysCons
    | -- shiftCo (10)
      MShiftCoVar
    | MShiftCoRefl
    | MShiftCoSym
    | MShiftCoTrans
    | MShiftCoCon
    | MShiftCoApp
    | MShiftCoPro
    | MShiftCoNth
    | MShiftCoArr
    | MShiftCoAll
    | -- shiftCos (2)
      MShiftCosNil
    | MShiftCosCons
    | -- shiftRCo (8)
      MShiftRCoVar
    | MShiftRCoRefl
    | MShiftRCoSym
    | MShiftRCoTrans
    | MShiftRCoSub
    | MShiftRCoNew
    | MShiftRCoArr
    | MShiftRCoAll
    | -- shiftRArg / shiftRArgs (5)
      MShiftRArgNom
    | MShiftRArgRep
    | MShiftRArgPhant
    | MShiftRArgsNil
    | MShiftRArgsCons
    | -- shiftE / shiftEs (8: EMatch, EVar, EApp, ETApp, ECon, ETy, Nil, Cons)
      MShiftEMatch
    | MShiftEVar
    | MShiftEApp
    | MShiftETApp
    | MShiftECon
    | MShiftETy
    | MShiftEsNil
    | MShiftEsCons
    | -- shiftRepl / shiftArg / shiftArgs / shiftEntry (11)
      MShiftRepl
    | MShiftArgTy
    | MShiftArgCo
    | MShiftArgsNil
    | MShiftArgsCons
    | MShiftEntryType
    | MShiftEntryTerm
    | MShiftEntryRet
    | MShiftEntryCoer
    | MShiftEntryCoerR
    | MShiftEntryTypeR
    | -- substVar / substKind / substTy / substTys (18)
      MSubstVarJust
    | MSubstVarNothing
    | MSubstKindType
    | MSubstKindTy
    | MSubstKindFun
    | MSubstTyMatchability
    | MSubstTyVar
    | MSubstTyArr
    | MSubstTyAll
    | MSubstTyPi
    | MSubstTyCoArr
    | MSubstTyCoArrR
    | MSubstTyCon
    | MSubstTyApp
    | MSubstTyPro
    | MSubstTyTm
    | MSubstTysNil
    | MSubstTysCons
    | -- substEVar / substE / substEs (10)
      MSubstEVarJust
    | MSubstEVarNothing
    | MSubstEMatch
    | MSubstEVar
    | MSubstEApp
    | MSubstETApp
    | MSubstECon
    | MSubstETy
    | MSubstEsNil
    | MSubstEsCons
    | -- substCoVar / substCo / substCos (16)
      MSubstCoVarJust
    | MSubstCoVarNom
    | MSubstCoVarRep
    | MSubstCoVarPhant
    | MSubstCoVar
    | MSubstCoRefl
    | MSubstCoSym
    | MSubstCoTrans
    | MSubstCoCon
    | MSubstCoApp
    | MSubstCoPro
    | MSubstCoNth
    | MSubstCoArr
    | MSubstCoAll
    | MSubstCosNil
    | MSubstCosCons
    | -- substRCoVar / substRCo / substRArg / substRArgs (17)
      MSubstRCoVarJust
    | MSubstRCoVarNom
    | MSubstRCoVarRep
    | MSubstRCoVarPhant
    | MSubstRCoVar
    | MSubstRCoRefl
    | MSubstRCoSym
    | MSubstRCoTrans
    | MSubstRCoSub
    | MSubstRCoNew
    | MSubstRCoArr
    | MSubstRCoAll
    | MSubstRArgNom
    | MSubstRArgRep
    | MSubstRArgPhant
    | MSubstRArgsNil
    | MSubstRArgsCons
    | -- argAt / argTy / substParamsKindD / substParamsD / substParamsListD / substParamsED / substParamsEsD (29)
      MArgAtNil
    | MArgAtZero
    | MArgAtSucc
    | MArgTyTy
    | MArgTyCo
    | MSubstParamsKindType
    | MSubstParamsKindTy
    | MSubstParamsKindFun
    | MSubstParamsMatchability
    | MSubstParamsVar
    | MSubstParamsArr
    | MSubstParamsAll
    | MSubstParamsPi
    | MSubstParamsCoArr
    | MSubstParamsCoArrR
    | MSubstParamsCon
    | MSubstParamsApp
    | MSubstParamsPro
    | MSubstParamsTm
    | MSubstParamsListNil
    | MSubstParamsListCons
    | MSubstParamsEMatch
    | MSubstParamsEVar
    | MSubstParamsEApp
    | MSubstParamsETApp
    | MSubstParamsEConNil
    | MSubstParamsETy
    | MSubstParamsEsNil
    | MSubstParamsEsCons
    | -- freshIndex / freshBoth / freshFlagK / freshFlagTy / freshFlagTys / freshFlagE / freshFlagEs (30)
      MFreshIndexZZ
    | MFreshIndexZS
    | MFreshIndexSZ
    | MFreshIndexSS
    | MFreshBothFalse
    | MFreshBothTrue
    | MFreshFlagKType
    | MFreshFlagKTy
    | MFreshFlagKFun
    | MFreshFlagTyVar
    | MFreshFlagTyMatchability
    | MFreshFlagTyArr
    | MFreshFlagTyAll
    | MFreshFlagTyPi
    | MFreshFlagTyCoArr
    | MFreshFlagTyCoArrR
    | MFreshFlagTyCon
    | MFreshFlagTyApp
    | MFreshFlagTyPro
    | MFreshFlagTyTm
    | MFreshFlagTysNil
    | MFreshFlagTysCons
    | MFreshFlagEMatch
    | MFreshFlagEVar
    | MFreshFlagEApp
    | MFreshFlagETApp
    | MFreshFlagEConNil
    | MFreshFlagETy
    | MFreshFlagEsNil
    | MFreshFlagEsCons
    | -- allTagTmLen / reflect / reflects / tagsTmTys / unreflect / unreflects (33)
      MAllTagTmLenNil
    | MAllTagTmLenCons
    | MReflectMatch
    | MReflectVar
    | MReflectConPro
    | MReflectConNonVanillaEx
    | MReflectConNonVanillaEq
    | MReflectConNonTm
    | MReflectLam
    | MReflectLamR
    | MReflectApp
    | MReflectTLam
    | MReflectTApp
    | MReflectCoLam
    | MReflectCoLamR
    | MReflectCoApp
    | MReflectCoAppR
    | MReflectCast
    | MReflectCastR
    | MReflectCase
    | MReflectCaseMatch
    | MReflectCaseR
    | MReflectLet
    | MReflectFix
    | MReflectTy
    | MReflectAbsurd
    | MReflectsNil
    | MReflectsCons
    | MTagsTmTysNil
    | MTagsTmTysCons
    | MUnreflectMatchability
    | MUnreflectVar
    | MUnreflectPro
    | MUnreflectTm
    | MUnreflectArr
    | MUnreflectAll
    | MUnreflectPi
    | MUnreflectCoArr
    | MUnreflectCoArrR
    | MUnreflectCon
    | MUnreflectApp
    | MUnreflectsNil
    | MUnreflectsCons
    | -- applyTyArgs / revAppendTys / tyArgs / slotOrder / declKind / relEntry / relCtx (23)
      MApplyTyArgsNil
    | MApplyTyArgsCons
    | MRevAppendTysNil
    | MRevAppendTysCons
    | MTyArgsNil
    | MTyArgsCons
    | MSlotOrderNil
    | MSlotOrderExType
    | MSlotOrderExTy
    | MSlotOrderExFun
    | MSlotOrderEq
    | MSlotOrderEqR
    | MSlotOrderField
    | MDeclKindNil
    | MDeclKindCons
    | MRelEntryTypeKType
    | MRelEntryTypeKTy
    | MRelEntryTypeKFun
    | MRelEntryTerm
    | MRelEntryRet
    | MRelEntryCoer
    | MRelEntryCoerR
    | MRelEntryTypeR
    | MRelCtxNil
    | MRelCtxCons
    | -- mkRetFun / galtTy / altTy (12)
      MMkRetFunReqTrue
    | MMkRetFunReqFalse
    | MMkRetFunSpec
    | MMkRetFunInf
    | MMkRetFunDict
    | MGaltTyNil
    | MGaltTyEx
    | MGaltTyEq
    | MGaltTyEqR
    | MGaltTyField
    | MAltTyNil
    | MAltTyCons
    deriving (Eq, Show)

-- | Ordered list of all relational meta-operation rules.
allMetaRules :: List MetaRule
allMetaRules = metaRulesAt MkSigTag

metaRulesAt :: SigTag -> List MetaRule
metaRulesAt MkSigTag =
    [ MShiftVarZero
    , MShiftVarSuccZero
    , MShiftVarSuccSucc
    , MThickZeroZero
    , MThickZeroSucc
    , MThickSuccZero
    , MThickSuccSuccJust
    , MThickSuccSuccNothing
    , MShiftKindType
    , MShiftKindTy
    , MShiftKindFun
    , MShiftTyMatchability
    , MShiftTyVar
    , MShiftTyArr
    , MShiftTyAll
    , MShiftTyPi
    , MShiftTyCoArr
    , MShiftTyCoArrR
    , MShiftTyCon
    , MShiftTyApp
    , MShiftTyPro
    , MShiftTyTm
    , MShiftTysNil
    , MShiftTysCons
    , MShiftCoVar
    , MShiftCoRefl
    , MShiftCoSym
    , MShiftCoTrans
    , MShiftCoCon
    , MShiftCoApp
    , MShiftCoPro
    , MShiftCoNth
    , MShiftCoArr
    , MShiftCoAll
    , MShiftCosNil
    , MShiftCosCons
    , MShiftRCoVar
    , MShiftRCoRefl
    , MShiftRCoSym
    , MShiftRCoTrans
    , MShiftRCoSub
    , MShiftRCoNew
    , MShiftRCoArr
    , MShiftRCoAll
    , MShiftRArgNom
    , MShiftRArgRep
    , MShiftRArgPhant
    , MShiftRArgsNil
    , MShiftRArgsCons
    , MShiftEMatch
    , MShiftEVar
    , MShiftEApp
    , MShiftETApp
    , MShiftECon
    , MShiftETy
    , MShiftEsNil
    , MShiftEsCons
    , MShiftRepl
    , MShiftArgTy
    , MShiftArgCo
    , MShiftArgsNil
    , MShiftArgsCons
    , MShiftEntryType
    , MShiftEntryTerm
    , MShiftEntryRet
    , MShiftEntryCoer
    , MShiftEntryCoerR
    , MShiftEntryTypeR
    , MSubstVarJust
    , MSubstVarNothing
    , MSubstKindType
    , MSubstKindTy
    , MSubstKindFun
    , MSubstTyMatchability
    , MSubstTyVar
    , MSubstTyArr
    , MSubstTyAll
    , MSubstTyPi
    , MSubstTyCoArr
    , MSubstTyCoArrR
    , MSubstTyCon
    , MSubstTyApp
    , MSubstTyPro
    , MSubstTyTm
    , MSubstTysNil
    , MSubstTysCons
    , MSubstEVarJust
    , MSubstEVarNothing
    , MSubstEMatch
    , MSubstEVar
    , MSubstEApp
    , MSubstETApp
    , MSubstECon
    , MSubstETy
    , MSubstEsNil
    , MSubstEsCons
    , MSubstCoVarJust
    , MSubstCoVarNom
    , MSubstCoVarRep
    , MSubstCoVarPhant
    , MSubstCoVar
    , MSubstCoRefl
    , MSubstCoSym
    , MSubstCoTrans
    , MSubstCoCon
    , MSubstCoApp
    , MSubstCoPro
    , MSubstCoNth
    , MSubstCoArr
    , MSubstCoAll
    , MSubstCosNil
    , MSubstCosCons
    , MSubstRCoVarJust
    , MSubstRCoVarNom
    , MSubstRCoVarRep
    , MSubstRCoVarPhant
    , MSubstRCoVar
    , MSubstRCoRefl
    , MSubstRCoSym
    , MSubstRCoTrans
    , MSubstRCoSub
    , MSubstRCoNew
    , MSubstRCoArr
    , MSubstRCoAll
    , MSubstRArgNom
    , MSubstRArgRep
    , MSubstRArgPhant
    , MSubstRArgsNil
    , MSubstRArgsCons
    , MArgAtNil
    , MArgAtZero
    , MArgAtSucc
    , MArgTyTy
    , MArgTyCo
    , MSubstParamsKindType
    , MSubstParamsKindTy
    , MSubstParamsKindFun
    , MSubstParamsMatchability
    , MSubstParamsVar
    , MSubstParamsArr
    , MSubstParamsAll
    , MSubstParamsPi
    , MSubstParamsCoArr
    , MSubstParamsCoArrR
    , MSubstParamsCon
    , MSubstParamsApp
    , MSubstParamsPro
    , MSubstParamsTm
    , MSubstParamsListNil
    , MSubstParamsListCons
    , MSubstParamsEMatch
    , MSubstParamsEVar
    , MSubstParamsEApp
    , MSubstParamsETApp
    , MSubstParamsEConNil
    , MSubstParamsETy
    , MSubstParamsEsNil
    , MSubstParamsEsCons
    , MFreshIndexZZ
    , MFreshIndexZS
    , MFreshIndexSZ
    , MFreshIndexSS
    , MFreshBothFalse
    , MFreshBothTrue
    , MFreshFlagKType
    , MFreshFlagKTy
    , MFreshFlagKFun
    , MFreshFlagTyVar
    , MFreshFlagTyMatchability
    , MFreshFlagTyArr
    , MFreshFlagTyAll
    , MFreshFlagTyPi
    , MFreshFlagTyCoArr
    , MFreshFlagTyCoArrR
    , MFreshFlagTyCon
    , MFreshFlagTyApp
    , MFreshFlagTyPro
    , MFreshFlagTyTm
    , MFreshFlagTysNil
    , MFreshFlagTysCons
    , MFreshFlagEMatch
    , MFreshFlagEVar
    , MFreshFlagEApp
    , MFreshFlagETApp
    , MFreshFlagEConNil
    , MFreshFlagETy
    , MFreshFlagEsNil
    , MFreshFlagEsCons
    , MAllTagTmLenNil
    , MAllTagTmLenCons
    , MReflectMatch
    , MReflectVar
    , MReflectConPro
    , MReflectConNonVanillaEx
    , MReflectConNonVanillaEq
    , MReflectConNonTm
    , MReflectLam
    , MReflectLamR
    , MReflectApp
    , MReflectTLam
    , MReflectTApp
    , MReflectCoLam
    , MReflectCoLamR
    , MReflectCoApp
    , MReflectCoAppR
    , MReflectCast
    , MReflectCastR
    , MReflectCase
    , MReflectCaseMatch
    , MReflectCaseR
    , MReflectLet
    , MReflectFix
    , MReflectTy
    , MReflectAbsurd
    , MReflectsNil
    , MReflectsCons
    , MTagsTmTysNil
    , MTagsTmTysCons
    , MUnreflectMatchability
    , MUnreflectVar
    , MUnreflectPro
    , MUnreflectTm
    , MUnreflectArr
    , MUnreflectAll
    , MUnreflectPi
    , MUnreflectCoArr
    , MUnreflectCoArrR
    , MUnreflectCon
    , MUnreflectApp
    , MUnreflectsNil
    , MUnreflectsCons
    , MApplyTyArgsNil
    , MApplyTyArgsCons
    , MRevAppendTysNil
    , MRevAppendTysCons
    , MTyArgsNil
    , MTyArgsCons
    , MSlotOrderNil
    , MSlotOrderExType
    , MSlotOrderExTy
    , MSlotOrderExFun
    , MSlotOrderEq
    , MSlotOrderEqR
    , MSlotOrderField
    , MDeclKindNil
    , MDeclKindCons
    , MRelEntryTypeKType
    , MRelEntryTypeKTy
    , MRelEntryTypeKFun
    , MRelEntryTerm
    , MRelEntryRet
    , MRelEntryCoer
    , MRelEntryCoerR
    , MRelEntryTypeR
    , MRelCtxNil
    , MRelCtxCons
    , MMkRetFunReqTrue
    , MMkRetFunReqFalse
    , MMkRetFunSpec
    , MMkRetFunInf
    , MMkRetFunDict
    , MGaltTyNil
    , MGaltTyEx
    , MGaltTyEq
    , MGaltTyEqR
    , MGaltTyField
    , MAltTyNil
    , MAltTyCons
    ]

-- | LF type of every relational meta-operation rule.
metaRuleFam :: MetaRule -> LFFam
-- shiftVar
metaRuleFam MShiftVarZero =
    -- x:0
    piSorts [FNat] (famShiftVar (synCon SZero) (LOVar Zero) (loApp1 SSucc (LOVar Zero)))
metaRuleFam MShiftVarSuccZero =
    -- c:0
    piSorts [FNat] (famShiftVar (loApp1 SSucc (LOVar Zero)) (synCon SZero) (synCon SZero))
metaRuleFam MShiftVarSuccSucc =
    -- c:2 x:1 y:0 -> ShiftVar c x y -> ShiftVar (S c) (S x) (S y)
    piSorts [FNat, FNat, FNat] (lpi (famShiftVar (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftVar (loApp1 SSucc (LOVar (Succ (Succ (Succ Zero))))) (loApp1 SSucc (LOVar (Succ (Succ Zero)))) (loApp1 SSucc (LOVar (Succ Zero)))))
-- thick
metaRuleFam MThickZeroZero =
    famThick (synCon SZero) (synCon SZero) (synCon SMayNatNothing)
metaRuleFam MThickZeroSucc =
    -- y:0
    piSorts [FNat] (famThick (synCon SZero) (loApp1 SSucc (LOVar Zero)) (loApp1 SMayNatJust (LOVar Zero)))
metaRuleFam MThickSuccZero =
    -- c:0
    piSorts [FNat] (famThick (loApp1 SSucc (LOVar Zero)) (synCon SZero) (loApp1 SMayNatJust (synCon SZero)))
metaRuleFam MThickSuccSuccJust =
    piSorts [FNat, FNat, FNat] (lpi (famThick (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 SMayNatJust (LOVar Zero))) (famThick (loApp1 SSucc (LOVar (Succ (Succ (Succ Zero))))) (loApp1 SSucc (LOVar (Succ (Succ Zero)))) (loApp1 SMayNatJust (loApp1 SSucc (LOVar (Succ Zero))))))
metaRuleFam MThickSuccSuccNothing =
    piSorts [FNat, FNat] (lpi (famThick (LOVar (Succ Zero)) (LOVar Zero) (synCon SMayNatNothing)) (famThick (loApp1 SSucc (LOVar (Succ (Succ Zero)))) (loApp1 SSucc (LOVar (Succ Zero))) (synCon SMayNatNothing)))
-- shiftKind
metaRuleFam MShiftKindType =
    piSorts [FNat] (famShiftKind (LOVar Zero) (synCon SKType) (synCon SKType))
metaRuleFam MShiftKindTy =
    -- c:2 a:1 a':0 -> ShiftTy c a a' -> ShiftKind c (KTy a) (KTy a')
    piSorts [FNat, FTy, FTy] (lpi (famShiftTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftKind (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SKTy (LOVar (Succ (Succ Zero)))) (loApp1 SKTy (LOVar (Succ Zero)))))
metaRuleFam MShiftKindFun =
    -- c:6 m:5 k1:4 k2:3 m':2 k1':1 k2':0
    -- p1: ShiftTy c m m'
    -- p2: ShiftKind c k1 k1'
    -- p3: ShiftKind (S c) k2 k2'
    -- res: ShiftKind c (KFun m k1 k2) (KFun m' k1' k2')
    piSorts
        [FNat, FTy, FKind, FKind, FTy, FKind, FKind]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famShiftKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famShiftKind (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                    (famShiftKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 SKFun (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 SKFun (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
                )
            )
        )
-- shiftTy
metaRuleFam MShiftTyMatchability =
    piSorts [FNat] (famShiftTy (LOVar Zero) (synCon STMatchability) (synCon STMatchability))
metaRuleFam MShiftTyVar =
    -- c:2 x:1 y:0 -> ShiftVar c x y -> ShiftTy c (TVar x) (TVar y)
    piSorts [FNat, FNat, FNat] (lpi (famShiftVar (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftTy (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STVar (LOVar (Succ (Succ Zero)))) (loApp1 STVar (LOVar (Succ Zero)))))
metaRuleFam MShiftTyArr =
    -- c:6 mf:5 a:4 b:3 mf':2 a':1 b':0
    piSorts
        [FNat, FTy, FTy, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                    (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
                )
            )
        )
metaRuleFam MShiftTyAll =
    -- c:6 mf:5 k:4 b:3 mf':2 k':1 b':0
    piSorts
        [FNat, FTy, FKind, FTy, FTy, FKind, FTy]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famShiftKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famShiftTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                    (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
                )
            )
        )
metaRuleFam MShiftTyPi =
    -- c:5 vis:4 a:3 b:2 a':1 b':0
    piSorts
        [FNat, FRetVis, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
            ( lpi
                (famShiftTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
                (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 STPi (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp3 STPi (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))
            )
        )
metaRuleFam MShiftTyCoArr =
    -- c:6 t1:5 t2:4 b:3 t1':2 t2':1 b':0
    piSorts
        [FNat, FTy, FTy, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famShiftTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                    (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
                )
            )
        )
metaRuleFam MShiftTyCoArrR =
    -- c:6 t1:5 t2:4 b:3 t1':2 t2':1 b':0
    piSorts
        [FNat, FTy, FTy, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famShiftTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                    (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
                )
            )
        )
metaRuleFam MShiftTyCon =
    -- c:1 d:0
    piSorts [FNat, FNat] (famShiftTy (LOVar (Succ Zero)) (loApp1 STCon (LOVar Zero)) (loApp1 STCon (LOVar Zero)))
metaRuleFam MShiftTyApp =
    -- c:4 f:3 a:2 f':1 a':0
    piSorts
        [FNat, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
            ( lpi
                (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
                (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 STApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 STApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))
            )
        )
metaRuleFam MShiftTyPro =
    -- c:6 d:5 i:4 ts:3 fs:2 ts':1 fs':0
    piSorts
        [FNat, FNat, FNat, FTys, FTys, FTys, FTys]
        ( lpi
            (famShiftTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
            ( lpi
                (famShiftTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
                (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))
            )
        )
metaRuleFam MShiftTyTm =
    -- c:2 e:1 e':0
    piSorts [FNat, FExpr, FExpr] (lpi (famShiftE (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftTy (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STTm (LOVar (Succ (Succ Zero)))) (loApp1 STTm (LOVar (Succ Zero)))))
-- shiftTys
metaRuleFam MShiftTysNil =
    piSorts [FNat] (famShiftTys (LOVar Zero) (synCon STysNil) (synCon STysNil))
metaRuleFam MShiftTysCons =
    -- c:4 t:3 ts:2 t':1 ts':0
    piSorts
        [FNat, FTy, FTys, FTy, FTys]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
            ( lpi
                (famShiftTys (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
                (famShiftTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))
            )
        )
-- shiftCo
metaRuleFam MShiftCoVar =
    piSorts [FNat, FNat, FNat] (lpi (famShiftVar (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftCo (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SCoVar (LOVar (Succ (Succ Zero)))) (loApp1 SCoVar (LOVar (Succ Zero)))))
metaRuleFam MShiftCoRefl =
    piSorts [FNat, FTy, FTy] (lpi (famShiftTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftCo (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SCoRefl (LOVar (Succ (Succ Zero)))) (loApp1 SCoRefl (LOVar (Succ Zero)))))
metaRuleFam MShiftCoSym =
    piSorts [FNat, FCo, FCo] (lpi (famShiftCo (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftCo (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SCoSym (LOVar (Succ (Succ Zero)))) (loApp1 SCoSym (LOVar (Succ Zero)))))
metaRuleFam MShiftCoTrans =
    piSorts
        [FNat, FCo, FCo, FCo, FCo]
        (lpi (famShiftCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftCo (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SCoTrans (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SCoTrans (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MShiftCoCon =
    -- c:3 d:2 cs:1 cs':0
    piSorts [FNat, FNat, FCos, FCos] (lpi (famShiftCos (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 SCoCon (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (loApp2 SCoCon (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))))
metaRuleFam MShiftCoApp =
    piSorts
        [FNat, FCo, FCo, FCo, FCo]
        (lpi (famShiftCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftCo (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SCoApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SCoApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MShiftCoPro =
    -- c:6 d:5 i:4 ts:3 cs:2 ts':1 cs':0
    piSorts
        [FNat, FNat, FNat, FTys, FCos, FTys, FCos]
        (lpi (famShiftTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftCos (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp4 SCoPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp4 SCoPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MShiftCoNth =
    -- c:3 k:2 co:1 co':0
    piSorts [FNat, FNat, FCo, FCo] (lpi (famShiftCo (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 SCoNth (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (loApp2 SCoNth (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))))
metaRuleFam MShiftCoArr =
    -- c:6 mf:5 c1:4 c2:3 mf':2 c1':1 c2':0
    piSorts
        [FNat, FTy, FCo, FCo, FTy, FCo, FCo]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famShiftCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                (lpi (famShiftCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (famShiftCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 SCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 SCoArr (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
metaRuleFam MShiftCoAll =
    -- c:6 mf:5 k:4 co:3 mf':2 k':1 co':0
    piSorts
        [FNat, FTy, FKind, FCo, FTy, FKind, FCo]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famShiftKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                (lpi (famShiftCo (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (famShiftCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 SCoAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 SCoAll (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
metaRuleFam MShiftCosNil =
    piSorts [FNat] (famShiftCos (LOVar Zero) (synCon SCosNil) (synCon SCosNil))
metaRuleFam MShiftCosCons =
    piSorts
        [FNat, FCo, FCos, FCo, FCos]
        (lpi (famShiftCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftCos (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftCos (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SCosCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SCosCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
-- shiftRCo
metaRuleFam MShiftRCoVar =
    piSorts [FNat, FNat, FNat] (lpi (famShiftVar (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftRCo (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRCoVar (LOVar (Succ (Succ Zero)))) (loApp1 SRCoVar (LOVar (Succ Zero)))))
metaRuleFam MShiftRCoRefl =
    piSorts [FNat, FTy, FTy] (lpi (famShiftTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftRCo (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRCoRefl (LOVar (Succ (Succ Zero)))) (loApp1 SRCoRefl (LOVar (Succ Zero)))))
metaRuleFam MShiftRCoSym =
    piSorts [FNat, FRCo, FRCo] (lpi (famShiftRCo (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftRCo (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRCoSym (LOVar (Succ (Succ Zero)))) (loApp1 SRCoSym (LOVar (Succ Zero)))))
metaRuleFam MShiftRCoTrans =
    piSorts
        [FNat, FRCo, FRCo, FRCo, FRCo]
        (lpi (famShiftRCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftRCo (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SRCoTrans (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SRCoTrans (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MShiftRCoSub =
    piSorts [FNat, FCo, FCo] (lpi (famShiftCo (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftRCo (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRCoSub (LOVar (Succ (Succ Zero)))) (loApp1 SRCoSub (LOVar (Succ Zero)))))
metaRuleFam MShiftRCoNew =
    piSorts [FNat, FNat, FTys, FTys] (lpi (famShiftTys (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftRCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 SRCoNew (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (loApp2 SRCoNew (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))))
metaRuleFam MShiftRCoArr =
    piSorts
        [FNat, FTy, FRCo, FRCo, FTy, FRCo, FRCo]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famShiftRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                (lpi (famShiftRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (famShiftRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 SRCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 SRCoArr (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
metaRuleFam MShiftRCoAll =
    piSorts
        [FNat, FTy, FKind, FRCo, FTy, FKind, FRCo]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famShiftKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                (lpi (famShiftRCo (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (famShiftRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 SRCoAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 SRCoAll (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
-- shiftRArg / shiftRArgs
metaRuleFam MShiftRArgNom =
    piSorts [FNat, FCo, FCo] (lpi (famShiftCo (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftRArg (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRANom (LOVar (Succ (Succ Zero)))) (loApp1 SRANom (LOVar (Succ Zero)))))
metaRuleFam MShiftRArgRep =
    piSorts [FNat, FRCo, FRCo] (lpi (famShiftRCo (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftRArg (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRARep (LOVar (Succ (Succ Zero)))) (loApp1 SRARep (LOVar (Succ Zero)))))
metaRuleFam MShiftRArgPhant =
    piSorts
        [FNat, FTy, FTy, FTy, FTy]
        (lpi (famShiftTy (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftRArg (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SRAPhant (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SRAPhant (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MShiftRArgsNil =
    piSorts [FNat] (famShiftRArgs (LOVar Zero) (synCon SRArgsNil) (synCon SRArgsNil))
metaRuleFam MShiftRArgsCons =
    piSorts
        [FNat, FRArg, FRArgs, FRArg, FRArgs]
        (lpi (famShiftRArg (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftRArgs (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftRArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SRArgsCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SRArgsCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
-- shiftE / shiftEs
metaRuleFam MShiftEMatch =
    piSorts [FNat, FMatchFlag] (famShiftE (LOVar (Succ Zero)) (loApp1 SEMatch (LOVar Zero)) (loApp1 SEMatch (LOVar Zero)))
metaRuleFam MShiftEVar =
    piSorts [FNat, FNat, FNat] (lpi (famShiftVar (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftE (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SEVar (LOVar (Succ (Succ Zero)))) (loApp1 SEVar (LOVar (Succ Zero)))))
metaRuleFam MShiftEApp =
    piSorts
        [FNat, FExpr, FExpr, FExpr, FExpr]
        (lpi (famShiftE (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftE (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SEApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SEApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MShiftETApp =
    piSorts
        [FNat, FExpr, FTy, FExpr, FTy]
        (lpi (famShiftE (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SETApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SETApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MShiftECon =
    -- c:11 d:10 i:9 ts:8 ord:7 xs:6 kos:5 es:4 ts':3 xs':2 kos':1 es':0
    piSorts
        [FNat, FNat, FNat, FTys, FSlotTags, FTys, FRArgs, FExprs, FTys, FTys, FRArgs, FExprs]
        ( lpi
            (famShiftTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ Zero)))))
            ( lpi
                (famShiftTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famShiftRArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famShiftEs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        ( famShiftE
                            (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))
                            (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                            (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        )
                    )
                )
            )
        )
metaRuleFam MShiftETy =
    piSorts [FNat, FTy, FTy] (lpi (famShiftTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftE (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SETy (LOVar (Succ (Succ Zero)))) (loApp1 SETy (LOVar (Succ Zero)))))
metaRuleFam MShiftEsNil =
    piSorts [FNat] (famShiftEs (LOVar Zero) (synCon SExprsNil) (synCon SExprsNil))
metaRuleFam MShiftEsCons =
    piSorts
        [FNat, FExpr, FExprs, FExpr, FExprs]
        (lpi (famShiftE (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftEs (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftEs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
-- shiftRepl / shiftArg / shiftArgs / shiftEntry
metaRuleFam MShiftRepl =
    -- c:6 t:5 k:4 e:3 t':2 k':1 e':0
    piSorts
        [FNat, FTy, FRArg, FExpr, FTy, FRArg, FExpr]
        ( lpi
            (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famShiftRArg (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                (lpi (famShiftE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (famShiftRepl (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 SRepl (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 SRepl (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
metaRuleFam MShiftArgTy =
    piSorts [FNat, FTy, FTy] (lpi (famShiftTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftArg (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SArgTy (LOVar (Succ (Succ Zero)))) (loApp1 SArgTy (LOVar (Succ Zero)))))
metaRuleFam MShiftArgCo =
    piSorts [FNat, FCo, FCo] (lpi (famShiftCo (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftArg (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SArgCo (LOVar (Succ (Succ Zero)))) (loApp1 SArgCo (LOVar (Succ Zero)))))
metaRuleFam MShiftArgsNil =
    piSorts [FNat] (famShiftArgs (LOVar Zero) (synCon SArgsNil) (synCon SArgsNil))
metaRuleFam MShiftArgsCons =
    piSorts
        [FNat, FArg, FArgs, FArg, FArgs]
        (lpi (famShiftArg (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftArgs (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SArgsCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SArgsCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MShiftEntryType =
    piSorts [FNat, FKind, FKind] (lpi (famShiftKind (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftEntry (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SEType (LOVar (Succ (Succ Zero)))) (loApp1 SEType (LOVar (Succ Zero)))))
metaRuleFam MShiftEntryTerm =
    piSorts [FNat, FTy, FTy] (lpi (famShiftTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftEntry (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SETerm (LOVar (Succ (Succ Zero)))) (loApp1 SETerm (LOVar (Succ Zero)))))
metaRuleFam MShiftEntryRet =
    piSorts [FNat, FTy, FTy] (lpi (famShiftTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftEntry (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SERet (LOVar (Succ (Succ Zero)))) (loApp1 SERet (LOVar (Succ Zero)))))
metaRuleFam MShiftEntryCoer =
    piSorts
        [FNat, FTy, FTy, FTy, FTy]
        (lpi (famShiftTy (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftEntry (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SECoer (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SECoer (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MShiftEntryCoerR =
    piSorts
        [FNat, FTy, FTy, FTy, FTy]
        (lpi (famShiftTy (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famShiftTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famShiftEntry (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SECoerR (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SECoerR (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MShiftEntryTypeR =
    piSorts [FNat, FTy, FTy] (lpi (famShiftTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famShiftEntry (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SETypeR (LOVar (Succ (Succ Zero)))) (loApp1 SETypeR (LOVar (Succ Zero)))))
-- substVar / substKind / substTy / substTys
metaRuleFam MSubstVarJust =
    -- s:1 y:0
    piSorts [FRepl, FNat] (famSubstVar (LOVar (Succ Zero)) (loApp1 SMayNatJust (LOVar Zero)) (loApp1 STVar (LOVar Zero)))
metaRuleFam MSubstVarNothing =
    -- t:2 k:1 e:0
    piSorts [FTy, FRArg, FExpr] (famSubstVar (loApp3 SRepl (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (synCon SMayNatNothing) (LOVar (Succ (Succ Zero))))
metaRuleFam MSubstKindType =
    piSorts [FNat, FRepl] (famSubstKind (LOVar (Succ Zero)) (LOVar Zero) (synCon SKType) (synCon SKType))
metaRuleFam MSubstKindTy =
    -- c:3 s:2 a:1 a':0
    piSorts [FNat, FRepl, FTy, FTy] (lpi (famSubstTy (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstKind (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SKTy (LOVar (Succ (Succ Zero)))) (loApp1 SKTy (LOVar (Succ Zero)))))
metaRuleFam MSubstKindFun =
    -- c:8 s:7 s':6 m:5 k1:4 k2:3 m':2 k1':1 k2':0
    -- p1: ShiftRepl 0 s s'
    -- p2: SubstTy c s m m'
    -- p3: SubstKind c s k1 k1'
    -- p4: SubstKind (S c) s' k2 k2'
    piSorts
        [FNat, FRepl, FRepl, FTy, FKind, FKind, FTy, FKind, FKind]
        ( lpi
            (famShiftRepl (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstKind (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famSubstKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp3 SKFun (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 SKFun (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MSubstTyMatchability =
    piSorts [FNat, FRepl] (famSubstTy (LOVar (Succ Zero)) (LOVar Zero) (synCon STMatchability) (synCon STMatchability))
metaRuleFam MSubstTyVar =
    -- c:4 s:3 x:2 mr:1 res:0
    -- p1: Thick c x mr
    -- p2: SubstVar s mr res
    piSorts
        [FNat, FRepl, FNat, FMayNat, FTy]
        (lpi (famThick (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (lpi (famSubstVar (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (loApp1 STVar (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))))
metaRuleFam MSubstTyArr =
    -- c:7 s:6 mf:5 a:4 b:3 mf':2 a':1 b':0
    piSorts
        [FNat, FRepl, FTy, FTy, FTy, FTy, FTy, FTy]
        ( lpi
            (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                (lpi (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
metaRuleFam MSubstTyAll =
    -- c:8 s:7 s':6 mf:5 k:4 b:3 mf':2 k':1 b':0
    piSorts
        [FNat, FRepl, FRepl, FTy, FKind, FTy, FTy, FKind, FTy]
        ( lpi
            (famShiftRepl (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MSubstTyPi =
    -- c:7 s:6 s':5 vis:4 a:3 b:2 a':1 b':0
    piSorts
        [FNat, FRepl, FRepl, FRetVis, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftRepl (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
            ( lpi
                (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famSubstTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                    (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 STPi (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp3 STPi (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
                )
            )
        )
metaRuleFam MSubstTyCoArr =
    -- c:8 s:7 s':6 t1:5 t2:4 b:3 t1':2 t2':1 b':0
    piSorts
        [FNat, FRepl, FRepl, FTy, FTy, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftRepl (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MSubstTyCoArrR =
    -- c:8 s:7 s':6 t1:5 t2:4 b:3 t1':2 t2':1 b':0
    piSorts
        [FNat, FRepl, FRepl, FTy, FTy, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftRepl (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MSubstTyCon =
    piSorts [FNat, FRepl, FNat] (famSubstTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 STCon (LOVar Zero)) (loApp1 STCon (LOVar Zero)))
metaRuleFam MSubstTyApp =
    -- c:5 s:4 f:3 a:2 f':1 a':0
    piSorts
        [FNat, FRepl, FTy, FTy, FTy, FTy]
        (lpi (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 STApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 STApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstTyPro =
    -- c:7 s:6 d:5 i:4 ts:3 fs:2 ts':1 fs':0
    piSorts
        [FNat, FRepl, FNat, FNat, FTys, FTys, FTys, FTys]
        (lpi (famSubstTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstTyTm =
    -- c:3 s:2 e:1 e':0
    piSorts [FNat, FRepl, FExpr, FExpr] (lpi (famSubstE (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstTy (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STTm (LOVar (Succ (Succ Zero)))) (loApp1 STTm (LOVar (Succ Zero)))))
metaRuleFam MSubstTysNil =
    piSorts [FNat, FRepl] (famSubstTys (LOVar (Succ Zero)) (LOVar Zero) (synCon STysNil) (synCon STysNil))
metaRuleFam MSubstTysCons =
    -- c:5 s:4 t:3 ts:2 t':1 ts':0
    piSorts
        [FNat, FRepl, FTy, FTys, FTy, FTys]
        (lpi (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
-- substEVar / substE / substEs
metaRuleFam MSubstEVarJust =
    piSorts [FRepl, FNat] (famSubstEVar (LOVar (Succ Zero)) (loApp1 SMayNatJust (LOVar Zero)) (loApp1 SEVar (LOVar Zero)))
metaRuleFam MSubstEVarNothing =
    piSorts [FTy, FRArg, FExpr] (famSubstEVar (loApp3 SRepl (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (synCon SMayNatNothing) (LOVar Zero))
metaRuleFam MSubstEMatch =
    piSorts [FNat, FRepl, FMatchFlag] (famSubstE (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 SEMatch (LOVar Zero)) (loApp1 SEMatch (LOVar Zero)))
metaRuleFam MSubstEVar =
    -- c:4 s:3 x:2 mr:1 res:0
    piSorts
        [FNat, FRepl, FNat, FMayNat, FExpr]
        (lpi (famThick (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (lpi (famSubstEVar (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (famSubstE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (loApp1 SEVar (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))))
metaRuleFam MSubstEApp =
    piSorts
        [FNat, FRepl, FExpr, FExpr, FExpr, FExpr]
        (lpi (famSubstE (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SEApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SEApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstETApp =
    piSorts
        [FNat, FRepl, FExpr, FTy, FExpr, FTy]
        (lpi (famSubstE (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SETApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SETApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstECon =
    -- c:12 s:11 d:10 i:9 ts:8 ord:7 xs:6 kos:5 es:4 ts':3 xs':2 kos':1 es':0
    piSorts
        [FNat, FRepl, FNat, FNat, FTys, FSlotTags, FTys, FRArgs, FExprs, FTys, FTys, FRArgs, FExprs]
        ( lpi
            (famSubstTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ Zero)))))
            ( lpi
                (famSubstTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstRArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstEs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        ( famSubstE
                            (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
                            (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))
                            (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                            (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        )
                    )
                )
            )
        )
metaRuleFam MSubstETy =
    piSorts [FNat, FRepl, FTy, FTy] (lpi (famSubstTy (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstE (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SETy (LOVar (Succ (Succ Zero)))) (loApp1 SETy (LOVar (Succ Zero)))))
metaRuleFam MSubstEsNil =
    piSorts [FNat, FRepl] (famSubstEs (LOVar (Succ Zero)) (LOVar Zero) (synCon SExprsNil) (synCon SExprsNil))
metaRuleFam MSubstEsCons =
    piSorts
        [FNat, FRepl, FExpr, FExprs, FExpr, FExprs]
        (lpi (famSubstE (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstEs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstEs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
-- substCoVar / substCo / substCos
metaRuleFam MSubstCoVarJust =
    piSorts [FRepl, FNat] (famSubstCoVar (LOVar (Succ Zero)) (loApp1 SMayNatJust (LOVar Zero)) (loApp1 SCoVar (LOVar Zero)))
metaRuleFam MSubstCoVarNom =
    piSorts [FTy, FCo, FExpr] (famSubstCoVar (loApp3 SRepl (LOVar (Succ (Succ Zero))) (loApp1 SRANom (LOVar (Succ Zero))) (LOVar Zero)) (synCon SMayNatNothing) (LOVar (Succ Zero)))
metaRuleFam MSubstCoVarRep =
    piSorts [FTy, FRCo, FExpr] (famSubstCoVar (loApp3 SRepl (LOVar (Succ (Succ Zero))) (loApp1 SRARep (LOVar (Succ Zero))) (LOVar Zero)) (synCon SMayNatNothing) (loApp1 SCoRefl (encConst ECUnitBody)))
metaRuleFam MSubstCoVarPhant =
    piSorts [FTy, FTy, FTy, FExpr] (famSubstCoVar (loApp3 SRepl (LOVar (Succ (Succ (Succ Zero)))) (loApp2 SRAPhant (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (LOVar Zero)) (synCon SMayNatNothing) (loApp1 SCoRefl (encConst ECUnitBody)))
metaRuleFam MSubstCoVar =
    piSorts
        [FNat, FRepl, FNat, FMayNat, FCo]
        (lpi (famThick (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (lpi (famSubstCoVar (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (loApp1 SCoVar (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))))
metaRuleFam MSubstCoRefl =
    piSorts [FNat, FRepl, FTy, FTy] (lpi (famSubstTy (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SCoRefl (LOVar (Succ (Succ Zero)))) (loApp1 SCoRefl (LOVar (Succ Zero)))))
metaRuleFam MSubstCoSym =
    piSorts [FNat, FRepl, FCo, FCo] (lpi (famSubstCo (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SCoSym (LOVar (Succ (Succ Zero)))) (loApp1 SCoSym (LOVar (Succ Zero)))))
metaRuleFam MSubstCoTrans =
    piSorts
        [FNat, FRepl, FCo, FCo, FCo, FCo]
        (lpi (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SCoTrans (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SCoTrans (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstCoCon =
    piSorts [FNat, FRepl, FNat, FCos, FCos] (lpi (famSubstCos (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 SCoCon (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (loApp2 SCoCon (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))))
metaRuleFam MSubstCoApp =
    piSorts
        [FNat, FRepl, FCo, FCo, FCo, FCo]
        (lpi (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SCoApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SCoApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstCoPro =
    piSorts
        [FNat, FRepl, FNat, FNat, FTys, FCos, FTys, FCos]
        (lpi (famSubstTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstCos (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp4 SCoPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp4 SCoPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstCoNth =
    piSorts [FNat, FRepl, FNat, FCo, FCo] (lpi (famSubstCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 SCoNth (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (loApp2 SCoNth (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))))
metaRuleFam MSubstCoArr =
    piSorts
        [FNat, FRepl, FTy, FCo, FCo, FTy, FCo, FCo]
        ( lpi
            (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                (lpi (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 SCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 SCoArr (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
metaRuleFam MSubstCoAll =
    piSorts
        [FNat, FRepl, FRepl, FTy, FKind, FCo, FTy, FKind, FCo]
        ( lpi
            (famShiftRepl (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstCo (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp3 SCoAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 SCoAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MSubstCosNil =
    piSorts [FNat, FRepl] (famSubstCos (LOVar (Succ Zero)) (LOVar Zero) (synCon SCosNil) (synCon SCosNil))
metaRuleFam MSubstCosCons =
    piSorts
        [FNat, FRepl, FCo, FCos, FCo, FCos]
        (lpi (famSubstCo (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstCos (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstCos (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SCosCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SCosCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
-- substRCoVar / substRCo / substRArg / substRArgs
metaRuleFam MSubstRCoVarJust =
    piSorts [FRepl, FNat] (famSubstRCoVar (LOVar (Succ Zero)) (loApp1 SMayNatJust (LOVar Zero)) (loApp1 SRCoVar (LOVar Zero)))
metaRuleFam MSubstRCoVarNom =
    piSorts [FTy, FCo, FExpr] (famSubstRCoVar (loApp3 SRepl (LOVar (Succ (Succ Zero))) (loApp1 SRANom (LOVar (Succ Zero))) (LOVar Zero)) (synCon SMayNatNothing) (loApp1 SRCoSub (LOVar (Succ Zero))))
metaRuleFam MSubstRCoVarRep =
    piSorts [FTy, FRCo, FExpr] (famSubstRCoVar (loApp3 SRepl (LOVar (Succ (Succ Zero))) (loApp1 SRARep (LOVar (Succ Zero))) (LOVar Zero)) (synCon SMayNatNothing) (LOVar (Succ Zero)))
metaRuleFam MSubstRCoVarPhant =
    piSorts [FTy, FTy, FTy, FExpr] (famSubstRCoVar (loApp3 SRepl (LOVar (Succ (Succ (Succ Zero)))) (loApp2 SRAPhant (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (LOVar Zero)) (synCon SMayNatNothing) (loApp1 SRCoSub (loApp1 SCoRefl (encConst ECUnitBody))))
metaRuleFam MSubstRCoVar =
    piSorts
        [FNat, FRepl, FNat, FMayNat, FRCo]
        (lpi (famThick (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (lpi (famSubstRCoVar (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (famSubstRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (loApp1 SRCoVar (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))))
metaRuleFam MSubstRCoRefl =
    piSorts [FNat, FRepl, FTy, FTy] (lpi (famSubstTy (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstRCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRCoRefl (LOVar (Succ (Succ Zero)))) (loApp1 SRCoRefl (LOVar (Succ Zero)))))
metaRuleFam MSubstRCoSym =
    piSorts [FNat, FRepl, FRCo, FRCo] (lpi (famSubstRCo (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstRCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRCoSym (LOVar (Succ (Succ Zero)))) (loApp1 SRCoSym (LOVar (Succ Zero)))))
metaRuleFam MSubstRCoTrans =
    piSorts
        [FNat, FRepl, FRCo, FRCo, FRCo, FRCo]
        (lpi (famSubstRCo (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SRCoTrans (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SRCoTrans (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstRCoSub =
    piSorts [FNat, FRepl, FCo, FCo] (lpi (famSubstCo (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstRCo (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRCoSub (LOVar (Succ (Succ Zero)))) (loApp1 SRCoSub (LOVar (Succ Zero)))))
metaRuleFam MSubstRCoNew =
    piSorts [FNat, FRepl, FNat, FTys, FTys] (lpi (famSubstTys (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstRCo (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 SRCoNew (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (loApp2 SRCoNew (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))))
metaRuleFam MSubstRCoArr =
    piSorts
        [FNat, FRepl, FTy, FRCo, FRCo, FTy, FRCo, FRCo]
        ( lpi
            (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famSubstRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                (lpi (famSubstRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (famSubstRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 SRCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 SRCoArr (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
metaRuleFam MSubstRCoAll =
    piSorts
        [FNat, FRepl, FRepl, FTy, FKind, FRCo, FTy, FKind, FRCo]
        ( lpi
            (famShiftRepl (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstRCo (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famSubstRCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp3 SRCoAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 SRCoAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MSubstRArgNom =
    piSorts [FNat, FRepl, FCo, FCo] (lpi (famSubstCo (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstRArg (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRANom (LOVar (Succ (Succ Zero)))) (loApp1 SRANom (LOVar (Succ Zero)))))
metaRuleFam MSubstRArgRep =
    piSorts [FNat, FRepl, FRCo, FRCo] (lpi (famSubstRCo (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstRArg (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRARep (LOVar (Succ (Succ Zero)))) (loApp1 SRARep (LOVar (Succ Zero)))))
metaRuleFam MSubstRArgPhant =
    piSorts
        [FNat, FRepl, FTy, FTy, FTy, FTy]
        (lpi (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstRArg (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SRAPhant (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SRAPhant (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstRArgsNil =
    piSorts [FNat, FRepl] (famSubstRArgs (LOVar (Succ Zero)) (LOVar Zero) (synCon SRArgsNil) (synCon SRArgsNil))
metaRuleFam MSubstRArgsCons =
    piSorts
        [FNat, FRepl, FRArg, FRArgs, FRArg, FRArgs]
        (lpi (famSubstRArg (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstRArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstRArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SRArgsCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SRArgsCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
-- argAt / argTy / substParams*
metaRuleFam MArgAtNil =
    piSorts [FNat] (famArgAt (synCon SArgsNil) (LOVar Zero) (loApp1 SArgTy (encConst ECUnitBody)))
metaRuleFam MArgAtZero =
    piSorts [FArg, FArgs] (famArgAt (loApp2 SArgsCons (LOVar (Succ Zero)) (LOVar Zero)) (synCon SZero) (LOVar (Succ Zero)))
metaRuleFam MArgAtSucc =
    -- a:3 as:2 x:1 res:0
    piSorts [FArg, FArgs, FNat, FArg] (lpi (famArgAt (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famArgAt (loApp2 SArgsCons (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (loApp1 SSucc (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
metaRuleFam MArgTyTy =
    piSorts [FTy] (famArgTy (loApp1 SArgTy (LOVar Zero)) (LOVar Zero))
metaRuleFam MArgTyCo =
    piSorts [FCo] (famArgTy (loApp1 SArgCo (LOVar Zero)) (encConst ECUnitBody))
metaRuleFam MSubstParamsKindType =
    piSorts [FNat, FArgs] (famSubstParamsKindD (LOVar (Succ Zero)) (LOVar Zero) (synCon SKType) (synCon SKType))
metaRuleFam MSubstParamsKindTy =
    piSorts [FNat, FArgs, FTy, FTy] (lpi (famSubstParamsD (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstParamsKindD (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SKTy (LOVar (Succ (Succ Zero)))) (loApp1 SKTy (LOVar (Succ Zero)))))
metaRuleFam MSubstParamsKindFun =
    -- d:8 env:7 senv:6 m:5 k1:4 k2:3 m':2 k1':1 k2':0
    -- p1: ShiftArgs 0 env senv
    -- p2: SubstParamsD d env m m'
    -- p3: SubstParamsKindD d env k1 k1'
    -- p4: SubstParamsKindD (S d) (ArgTy (TVar 0) : senv) k2 k2'
    piSorts
        [FNat, FArgs, FArgs, FTy, FKind, FKind, FTy, FKind, FKind]
        ( lpi
            (famShiftArgs (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstParamsKindD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstParamsKindD (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (loApp2 SArgsCons (loApp1 SArgTy (loApp1 STVar (synCon SZero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famSubstParamsKindD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp3 SKFun (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 SKFun (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MSubstParamsMatchability =
    piSorts [FNat, FArgs] (famSubstParamsD (LOVar (Succ Zero)) (LOVar Zero) (synCon STMatchability) (synCon STMatchability))
metaRuleFam MSubstParamsVar =
    -- d:4 env:3 x:2 a:1 t:0
    piSorts
        [FNat, FArgs, FNat, FArg, FTy]
        (lpi (famArgAt (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (lpi (famArgTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (loApp1 STVar (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))))
metaRuleFam MSubstParamsArr =
    -- d:7 env:6 mf:5 a:4 b:3 mf':2 a':1 b':0
    piSorts
        [FNat, FArgs, FTy, FTy, FTy, FTy, FTy, FTy]
        ( lpi
            (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                (lpi (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
metaRuleFam MSubstParamsAll =
    -- d:8 env:7 senv:6 mf:5 k:4 b:3 mf':2 k':1 b':0
    piSorts
        [FNat, FArgs, FArgs, FTy, FKind, FTy, FTy, FKind, FTy]
        ( lpi
            (famShiftArgs (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstParamsKindD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstParamsD (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (loApp2 SArgsCons (loApp1 SArgTy (loApp1 STVar (synCon SZero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MSubstParamsPi =
    -- d:7 env:6 senv:5 vis:4 a:3 b:2 a':1 b':0
    piSorts
        [FNat, FArgs, FArgs, FRetVis, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftArgs (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
            ( lpi
                (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famSubstParamsD (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp2 SArgsCons (loApp1 SArgTy (loApp1 STVar (synCon SZero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                    (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 STPi (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp3 STPi (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
                )
            )
        )
metaRuleFam MSubstParamsCoArr =
    -- d:8 env:7 senv:6 t1:5 t2:4 b:3 t1':2 t2':1 b':0
    piSorts
        [FNat, FArgs, FArgs, FTy, FTy, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftArgs (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstParamsD (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (loApp2 SArgsCons (loApp1 SArgTy (loApp1 STVar (synCon SZero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MSubstParamsCoArrR =
    -- d:8 env:7 senv:6 t1:5 t2:4 b:3 t1':2 t2':1 b':0
    piSorts
        [FNat, FArgs, FArgs, FTy, FTy, FTy, FTy, FTy, FTy]
        ( lpi
            (famShiftArgs (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstParamsD (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (loApp2 SArgsCons (loApp1 SArgTy (loApp1 STVar (synCon SZero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MSubstParamsCon =
    piSorts [FNat, FArgs, FNat] (famSubstParamsD (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 STCon (LOVar Zero)) (loApp1 STCon (LOVar Zero)))
metaRuleFam MSubstParamsApp =
    piSorts
        [FNat, FArgs, FTy, FTy, FTy, FTy]
        (lpi (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 STApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 STApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstParamsPro =
    piSorts
        [FNat, FArgs, FNat, FNat, FTys, FTys, FTys, FTys]
        (lpi (famSubstParamsListD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstParamsListD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstParamsTm =
    piSorts [FNat, FArgs, FExpr, FExpr] (lpi (famSubstParamsED (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STTm (LOVar (Succ (Succ Zero)))) (loApp1 STTm (LOVar (Succ Zero)))))
metaRuleFam MSubstParamsListNil =
    piSorts [FNat, FArgs] (famSubstParamsListD (LOVar (Succ Zero)) (LOVar Zero) (synCon STysNil) (synCon STysNil))
metaRuleFam MSubstParamsListCons =
    piSorts
        [FNat, FArgs, FTy, FTys, FTy, FTys]
        (lpi (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstParamsListD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstParamsListD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstParamsEMatch =
    piSorts [FNat, FArgs, FMatchFlag] (famSubstParamsED (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 SEMatch (LOVar Zero)) (loApp1 SEMatch (LOVar Zero)))
metaRuleFam MSubstParamsEVar =
    -- d:5 env:4 x:3 a:2 t:1 e:0
    piSorts
        [FNat, FArgs, FNat, FArg, FTy, FExpr]
        (lpi (famArgAt (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (lpi (famArgTy (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (lpi (famUnreflect (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famSubstParamsED (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp1 SEVar (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero))))))))
metaRuleFam MSubstParamsEApp =
    piSorts
        [FNat, FArgs, FExpr, FExpr, FExpr, FExpr]
        (lpi (famSubstParamsED (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstParamsED (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstParamsED (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SEApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SEApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstParamsETApp =
    piSorts
        [FNat, FArgs, FExpr, FTy, FExpr, FTy]
        (lpi (famSubstParamsED (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstParamsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstParamsED (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SETApp (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SETApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MSubstParamsEConNil =
    -- d:10 env:9 d0:8 i:7 ts:6 ord:5 xs:4 es:3 ts':2 xs':1 es':0
    piSorts
        [FNat, FArgs, FNat, FNat, FTys, FSlotTags, FTys, FExprs, FTys, FTys, FExprs]
        ( lpi
            (famSubstParamsListD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famSubstParamsListD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famSubstParamsEsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                    ( famSubstParamsED
                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))
                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))
                        (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (synCon SRArgsNil) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                        (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (synCon SRArgsNil) (LOVar (Succ (Succ (Succ Zero)))))
                    )
                )
            )
        )
metaRuleFam MSubstParamsETy =
    piSorts [FNat, FArgs, FTy, FTy] (lpi (famSubstParamsD (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famSubstParamsED (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SETy (LOVar (Succ (Succ Zero)))) (loApp1 SETy (LOVar (Succ Zero)))))
metaRuleFam MSubstParamsEsNil =
    piSorts [FNat, FArgs] (famSubstParamsEsD (LOVar (Succ Zero)) (LOVar Zero) (synCon SExprsNil) (synCon SExprsNil))
metaRuleFam MSubstParamsEsCons =
    piSorts
        [FNat, FArgs, FExpr, FExprs, FExpr, FExprs]
        (lpi (famSubstParamsED (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famSubstParamsEsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famSubstParamsEsD (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
-- freshIndex / freshBoth / freshFlag*
metaRuleFam MFreshIndexZZ =
    famFreshIndex (synCon SZero) (synCon SZero) (synCon SBoolFalse)
metaRuleFam MFreshIndexZS =
    piSorts [FNat] (famFreshIndex (synCon SZero) (loApp1 SSucc (LOVar Zero)) (synCon SBoolTrue))
metaRuleFam MFreshIndexSZ =
    piSorts [FNat] (famFreshIndex (loApp1 SSucc (LOVar Zero)) (synCon SZero) (synCon SBoolTrue))
metaRuleFam MFreshIndexSS =
    piSorts [FNat, FNat, FBool] (lpi (famFreshIndex (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famFreshIndex (loApp1 SSucc (LOVar (Succ (Succ (Succ Zero))))) (loApp1 SSucc (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
metaRuleFam MFreshBothFalse =
    piSorts [FBool] (famFreshBoth (synCon SBoolFalse) (LOVar Zero) (synCon SBoolFalse))
metaRuleFam MFreshBothTrue =
    piSorts [FBool] (famFreshBoth (synCon SBoolTrue) (LOVar Zero) (LOVar Zero))
metaRuleFam MFreshFlagKType =
    piSorts [FNat] (famFreshFlagK (LOVar Zero) (synCon SKType) (synCon SBoolTrue))
metaRuleFam MFreshFlagKTy =
    piSorts [FNat, FTy, FBool] (lpi (famFreshFlagTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famFreshFlagK (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SKTy (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
metaRuleFam MFreshFlagKFun =
    -- x:8 m:7 k1:6 k2:5 bm:4 b1:3 b2:2 b12:1 res:0
    piSorts
        [FNat, FTy, FKind, FKind, FBool, FBool, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
            ( lpi
                (famFreshFlagK (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famFreshFlagK (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famFreshFlagK (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (loApp3 SKFun (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        )
                    )
                )
            )
        )
metaRuleFam MFreshFlagTyVar =
    piSorts [FNat, FNat, FBool] (lpi (famFreshIndex (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famFreshFlagTy (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STVar (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
metaRuleFam MFreshFlagTyMatchability =
    piSorts [FNat] (famFreshFlagTy (LOVar Zero) (synCon STMatchability) (synCon SBoolTrue))
metaRuleFam MFreshFlagTyArr =
    -- x:8 a0:7 a1:6 a2:5 b0:4 b1:3 b2:2 b12:1 res:0
    piSorts
        [FNat, FTy, FTy, FTy, FBool, FBool, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
            ( lpi
                (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        )
                    )
                )
            )
        )
metaRuleFam MFreshFlagTyAll =
    -- x:8 a0:7 k:6 a2:5 b0:4 b1:3 b2:2 b12:1 res:0
    piSorts
        [FNat, FTy, FKind, FTy, FBool, FBool, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
            ( lpi
                (famFreshFlagK (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famFreshFlagTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        )
                    )
                )
            )
        )
metaRuleFam MFreshFlagTyPi =
    -- x:6 vis:5 a1:4 a2:3 b1:2 b2:1 res:0
    piSorts
        [FNat, FRetVis, FTy, FTy, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famFreshFlagTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famFreshBoth (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
                    (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 STPi (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))))
                )
            )
        )
metaRuleFam MFreshFlagTyCoArr =
    -- x:8 a0:7 a1:6 a2:5 b0:4 b1:3 b2:2 b12:1 res:0
    piSorts
        [FNat, FTy, FTy, FTy, FBool, FBool, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
            ( lpi
                (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famFreshFlagTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        )
                    )
                )
            )
        )
metaRuleFam MFreshFlagTyCoArrR =
    -- x:8 a0:7 a1:6 a2:5 b0:4 b1:3 b2:2 b12:1 res:0
    piSorts
        [FNat, FTy, FTy, FTy, FBool, FBool, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
            ( lpi
                (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famFreshFlagTy (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        )
                    )
                )
            )
        )
metaRuleFam MFreshFlagTyCon =
    piSorts [FNat, FNat] (famFreshFlagTy (LOVar (Succ Zero)) (loApp1 STCon (LOVar Zero)) (synCon SBoolTrue))
metaRuleFam MFreshFlagTyApp =
    -- x:5 a0:4 a1:3 b0:2 b1:1 res:0
    piSorts
        [FNat, FTy, FTy, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                (lpi (famFreshBoth (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp2 STApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero))))))
            )
        )
metaRuleFam MFreshFlagTyPro =
    -- x:7 d:6 i:5 ts:4 fs:3 b0:2 b1:1 res:0
    piSorts
        [FNat, FNat, FNat, FTys, FTys, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famFreshFlagTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                (lpi (famFreshBoth (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero))))))
            )
        )
metaRuleFam MFreshFlagTyTm =
    piSorts [FNat, FExpr, FBool] (lpi (famFreshFlagE (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famFreshFlagTy (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STTm (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
metaRuleFam MFreshFlagTysNil =
    piSorts [FNat] (famFreshFlagTys (LOVar Zero) (synCon STysNil) (synCon SBoolTrue))
metaRuleFam MFreshFlagTysCons =
    -- x:5 t:4 ts:3 b0:2 b1:1 res:0
    piSorts
        [FNat, FTy, FTys, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famFreshFlagTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                (lpi (famFreshBoth (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famFreshFlagTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero))))))
            )
        )
metaRuleFam MFreshFlagEMatch =
    piSorts [FNat, FMatchFlag] (famFreshFlagE (LOVar (Succ Zero)) (loApp1 SEMatch (LOVar Zero)) (synCon SBoolTrue))
metaRuleFam MFreshFlagEVar =
    piSorts [FNat, FNat, FBool] (lpi (famFreshIndex (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famFreshFlagE (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SEVar (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
metaRuleFam MFreshFlagEApp =
    -- x:5 a0:4 a1:3 b0:2 b1:1 res:0
    piSorts
        [FNat, FExpr, FExpr, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagE (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famFreshFlagE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                (lpi (famFreshBoth (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famFreshFlagE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp2 SEApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero))))))
            )
        )
metaRuleFam MFreshFlagETApp =
    piSorts
        [FNat, FExpr, FTy, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagE (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famFreshFlagTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                (lpi (famFreshBoth (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famFreshFlagE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp2 SETApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero))))))
            )
        )
metaRuleFam MFreshFlagEConNil =
    -- x:11 d:10 i:9 ts:8 ord:7 xs:6 es:5 bts:4 bxs:3 bes:2 bxe:1 res:0
    piSorts
        [FNat, FNat, FNat, FTys, FSlotTags, FTys, FExprs, FBool, FBool, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
            ( lpi
                (famFreshFlagTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famFreshFlagEs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famFreshBoth (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famFreshFlagE (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (synCon SRArgsNil) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        )
                    )
                )
            )
        )
metaRuleFam MFreshFlagETy =
    piSorts [FNat, FTy, FBool] (lpi (famFreshFlagTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famFreshFlagE (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SETy (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
metaRuleFam MFreshFlagEsNil =
    piSorts [FNat] (famFreshFlagEs (LOVar Zero) (synCon SExprsNil) (synCon SBoolTrue))
metaRuleFam MFreshFlagEsCons =
    piSorts
        [FNat, FExpr, FExprs, FBool, FBool, FBool]
        ( lpi
            (famFreshFlagE (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famFreshFlagEs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                (lpi (famFreshBoth (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famFreshFlagEs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero))))))
            )
        )
-- allTagTmLen / reflect / reflects / tagsTmTys / unreflect / unreflects
metaRuleFam MAllTagTmLenNil =
    famAllTagTmLen (synCon SSlotTagsNil) (synCon SExprsNil) (synCon SBoolTrue)
metaRuleFam MAllTagTmLenCons =
    -- ord:3 e:2 es:1 b:0
    piSorts
        [FSlotTags, FExpr, FExprs, FBool]
        (lpi (famAllTagTmLen (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)) (LOVar Zero)) (famAllTagTmLen (loApp2 SSlotTagsCons (synCon STagTm) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
metaRuleFam MReflectMatch =
    piSorts [FMatchFlag] (famReflect (loApp1 SEMatch (LOVar Zero)) (loApp1 STTm (loApp1 SEMatch (LOVar Zero))))
metaRuleFam MReflectVar =
    piSorts [FNat] (famReflect (loApp1 SEVar (LOVar Zero)) (loApp1 STVar (LOVar Zero)))
metaRuleFam MReflectConPro =
    -- d:5 i:4 ts:3 ord:2 es:1 fs:0
    -- p1: AllTagTmLen ord es True
    -- p2: Reflects es fs
    piSorts
        [FNat, FNat, FTys, FSlotTags, FExprs, FTys]
        ( lpi
            (famAllTagTmLen (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (synCon SBoolTrue))
            ( lpi
                (famReflects (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)))
                (famReflect (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (synCon STysNil) (synCon SRArgsNil) (LOVar (Succ (Succ (Succ Zero))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))))
            )
        )
metaRuleFam MReflectConNonVanillaEx =
    -- d:7 i:6 ts:5 ord:4 x:3 xs:2 kos:1 es:0
    piSorts
        [FNat, FNat, FTys, FSlotTags, FTy, FTys, FRArgs, FExprs]
        ( famReflect
            (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero)) (LOVar Zero))
            (loApp1 STTm (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero)) (LOVar Zero)))
        )
metaRuleFam MReflectConNonVanillaEq =
    -- d:6 i:5 ts:4 ord:3 k:2 kos:1 es:0
    piSorts
        [FNat, FNat, FTys, FSlotTags, FRArg, FRArgs, FExprs]
        ( famReflect
            (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (synCon STysNil) (loApp2 SRArgsCons (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (LOVar Zero))
            (loApp1 STTm (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (synCon STysNil) (loApp2 SRArgsCons (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (LOVar Zero)))
        )
metaRuleFam MReflectConNonTm =
    -- d:4 i:3 ts:2 ord:1 es:0
    piSorts
        [FNat, FNat, FTys, FSlotTags, FExprs]
        ( lpi
            (famAllTagTmLen (LOVar (Succ Zero)) (LOVar Zero) (synCon SBoolFalse))
            ( famReflect
                (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (synCon STysNil) (synCon SRArgsNil) (LOVar (Succ Zero)))
                (loApp1 STTm (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (synCon STysNil) (synCon SRArgsNil) (LOVar (Succ Zero))))
            )
        )
metaRuleFam MReflectLam =
    piSorts [FTy, FExpr] (famReflect (loApp2 SELam (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp2 SELam (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectLamR =
    piSorts [FRetVis, FTy, FExpr] (famReflect (loApp3 SELamR (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp3 SELamR (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectApp =
    piSorts [FExpr, FExpr] (famReflect (loApp2 SEApp (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp2 SEApp (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectTLam =
    piSorts [FKind, FExpr] (famReflect (loApp2 SETLam (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp2 SETLam (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectTApp =
    piSorts [FExpr, FTy] (famReflect (loApp2 SETApp (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp2 SETApp (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectCoLam =
    piSorts [FTy, FTy, FExpr] (famReflect (loApp3 SECoLam (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp3 SECoLam (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectCoLamR =
    piSorts [FTy, FTy, FExpr] (famReflect (loApp3 SECoLamR (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp3 SECoLamR (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectCoApp =
    piSorts [FExpr, FCo] (famReflect (loApp2 SECoApp (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp2 SECoApp (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectCoAppR =
    piSorts [FExpr, FRCo] (famReflect (loApp2 SECoAppR (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp2 SECoAppR (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectCast =
    piSorts [FExpr, FCo] (famReflect (loApp2 SECast (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp2 SECast (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectCastR =
    piSorts [FExpr, FRCo] (famReflect (loApp2 SECastR (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp2 SECastR (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectCase =
    piSorts [FExpr, FTy, FExprs] (famReflect (loApp3 SECase (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp3 SECase (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectCaseMatch =
    piSorts [FExpr, FTy, FExpr, FExpr] (famReflect (loApp4 SECaseMatch (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp4 SECaseMatch (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectCaseR =
    piSorts [FTy, FExpr, FCo, FTy, FExprs] (famReflect (loApp5 SECaseR (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp5 SECaseR (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectLet =
    piSorts [FTy, FExpr, FExpr] (famReflect (loApp3 SELet (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp3 SELet (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectFix =
    piSorts [FTy, FExpr] (famReflect (loApp2 SEFix (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp2 SEFix (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectTy =
    piSorts [FTy] (famReflect (loApp1 SETy (LOVar Zero)) (LOVar Zero))
metaRuleFam MReflectAbsurd =
    piSorts [FTy, FCo] (famReflect (loApp2 SEAbsurd (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 STTm (loApp2 SEAbsurd (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MReflectsNil =
    famReflects (synCon SExprsNil) (synCon STysNil)
metaRuleFam MReflectsCons =
    piSorts
        [FExpr, FExprs, FTy, FTys]
        (lpi (famReflect (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famReflects (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famReflects (loApp2 SExprsCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
metaRuleFam MTagsTmTysNil =
    famTagsTmTys (synCon STysNil) (synCon SSlotTagsNil)
metaRuleFam MTagsTmTysCons =
    piSorts [FTy, FTys, FSlotTags] (lpi (famTagsTmTys (LOVar (Succ Zero)) (LOVar Zero)) (famTagsTmTys (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (loApp2 SSlotTagsCons (synCon STagTm) (LOVar (Succ Zero)))))
metaRuleFam MUnreflectMatchability =
    famUnreflect (synCon STMatchability) (loApp1 SETy (synCon STMatchability))
metaRuleFam MUnreflectVar =
    piSorts [FNat] (famUnreflect (loApp1 STVar (LOVar Zero)) (loApp1 SEVar (LOVar Zero)))
metaRuleFam MUnreflectPro =
    -- d:5 i:4 ts:3 fs:2 ord:1 es:0
    piSorts
        [FNat, FNat, FTys, FTys, FSlotTags, FExprs]
        ( lpi
            (famTagsTmTys (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)))
            ( lpi
                (famUnreflects (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
                (famUnreflect (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (synCon STysNil) (synCon SRArgsNil) (LOVar (Succ (Succ Zero)))))
            )
        )
metaRuleFam MUnreflectTm =
    piSorts [FExpr] (famUnreflect (loApp1 STTm (LOVar Zero)) (LOVar Zero))
metaRuleFam MUnreflectArr =
    piSorts [FTy, FTy, FTy] (famUnreflect (loApp3 STArr (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 SETy (loApp3 STArr (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MUnreflectAll =
    piSorts [FTy, FKind, FTy] (famUnreflect (loApp3 STAll (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 SETy (loApp3 STAll (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MUnreflectPi =
    piSorts [FRetVis, FTy, FTy] (famUnreflect (loApp3 STPi (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 SETy (loApp3 STPi (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MUnreflectCoArr =
    piSorts [FTy, FTy, FTy] (famUnreflect (loApp3 STCoArr (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 SETy (loApp3 STCoArr (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MUnreflectCoArrR =
    piSorts [FTy, FTy, FTy] (famUnreflect (loApp3 STCoArrR (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 SETy (loApp3 STCoArrR (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MUnreflectCon =
    piSorts [FNat] (famUnreflect (loApp1 STCon (LOVar Zero)) (loApp1 SETy (loApp1 STCon (LOVar Zero))))
metaRuleFam MUnreflectApp =
    piSorts [FTy, FTy] (famUnreflect (loApp2 STApp (LOVar (Succ Zero)) (LOVar Zero)) (loApp1 SETy (loApp2 STApp (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MUnreflectsNil =
    famUnreflects (synCon STysNil) (synCon SExprsNil)
metaRuleFam MUnreflectsCons =
    piSorts
        [FTy, FTys, FExpr, FExprs]
        (lpi (famUnreflect (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famUnreflects (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famUnreflects (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
-- applyTyArgs / revAppendTys / tyArgs / slotOrder / declKind / relEntry / relCtx
metaRuleFam MApplyTyArgsNil =
    piSorts [FTy] (famApplyTyArgs (LOVar Zero) (synCon STysNil) (LOVar Zero))
metaRuleFam MApplyTyArgsCons =
    -- f:3 t:2 ts:1 res:0
    piSorts [FTy, FTy, FTys, FTy] (lpi (famApplyTyArgs (loApp2 STApp (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero)) (LOVar Zero)) (famApplyTyArgs (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
metaRuleFam MRevAppendTysNil =
    piSorts [FTys] (famRevAppendTys (synCon STysNil) (LOVar Zero) (LOVar Zero))
metaRuleFam MRevAppendTysCons =
    -- u:3 us:2 acc:1 res:0
    piSorts [FTy, FTys, FTys, FTys] (lpi (famRevAppendTys (LOVar (Succ (Succ Zero))) (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (LOVar Zero)) (famRevAppendTys (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))))
metaRuleFam MTyArgsNil =
    famTyArgs (synCon STysNil) (synCon SArgsNil)
metaRuleFam MTyArgsCons =
    piSorts [FTy, FTys, FArgs] (lpi (famTyArgs (LOVar (Succ Zero)) (LOVar Zero)) (famTyArgs (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (loApp2 SArgsCons (loApp1 SArgTy (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ Zero)))))
metaRuleFam MSlotOrderNil =
    famSlotOrder (synCon SSlotsNil) (synCon SSlotTagsNil)
metaRuleFam MSlotOrderExType =
    piSorts [FSlots, FSlotTags] (lpi (famSlotOrder (LOVar (Succ Zero)) (LOVar Zero)) (famSlotOrder (loApp2 SSlotsCons (loApp1 SSEx (synCon SKType)) (LOVar (Succ (Succ Zero)))) (loApp2 SSlotTagsCons (synCon STagTy) (LOVar (Succ Zero)))))
metaRuleFam MSlotOrderExTy =
    piSorts [FTy, FSlots, FSlotTags] (lpi (famSlotOrder (LOVar (Succ Zero)) (LOVar Zero)) (famSlotOrder (loApp2 SSlotsCons (loApp1 SSEx (loApp1 SKTy (LOVar (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (loApp2 SSlotTagsCons (synCon STagTyK) (LOVar (Succ Zero)))))
metaRuleFam MSlotOrderExFun =
    piSorts
        [FTy, FKind, FKind, FSlots, FSlotTags]
        (lpi (famSlotOrder (LOVar (Succ Zero)) (LOVar Zero)) (famSlotOrder (loApp2 SSlotsCons (loApp1 SSEx (loApp3 SKFun (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))) (loApp2 SSlotTagsCons (synCon STagTyArr) (LOVar (Succ Zero)))))
metaRuleFam MSlotOrderEq =
    piSorts [FTy, FTy, FSlots, FSlotTags] (lpi (famSlotOrder (LOVar (Succ Zero)) (LOVar Zero)) (famSlotOrder (loApp2 SSlotsCons (loApp2 SSEq (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero)))) (loApp2 SSlotTagsCons (synCon STagCo) (LOVar (Succ Zero)))))
metaRuleFam MSlotOrderEqR =
    piSorts [FTy, FTy, FSlots, FSlotTags] (lpi (famSlotOrder (LOVar (Succ Zero)) (LOVar Zero)) (famSlotOrder (loApp2 SSlotsCons (loApp2 SSEqR (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero)))) (loApp2 SSlotTagsCons (synCon STagCo) (LOVar (Succ Zero)))))
metaRuleFam MSlotOrderField =
    piSorts [FBool, FTy, FSlots, FSlotTags] (lpi (famSlotOrder (LOVar (Succ Zero)) (LOVar Zero)) (famSlotOrder (loApp2 SSlotsCons (loApp2 SSField (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero)))) (loApp2 SSlotTagsCons (synCon STagTm) (LOVar (Succ Zero)))))
metaRuleFam MDeclKindNil =
    famDeclKind (synCon SKindsNil) (synCon SKType)
metaRuleFam MDeclKindCons =
    piSorts [FKind, FKinds, FKind] (lpi (famDeclKind (LOVar (Succ Zero)) (LOVar Zero)) (famDeclKind (loApp2 SKindsCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (loApp3 SKFun (encConst ECMatchableTy) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))))
metaRuleFam MRelEntryTypeKType =
    famRelEntry (loApp1 SEType (synCon SKType)) (loApp1 SEType (synCon SKType))
metaRuleFam MRelEntryTypeKTy =
    piSorts [FTy] (famRelEntry (loApp1 SEType (loApp1 SKTy (LOVar Zero))) (loApp1 SETypeR (LOVar Zero)))
metaRuleFam MRelEntryTypeKFun =
    piSorts [FTy, FKind, FKind] (famRelEntry (loApp1 SEType (loApp3 SKFun (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))) (loApp1 SEType (loApp3 SKFun (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))))
metaRuleFam MRelEntryTerm =
    piSorts [FTy] (famRelEntry (loApp1 SETerm (LOVar Zero)) (loApp1 SETerm (LOVar Zero)))
metaRuleFam MRelEntryRet =
    piSorts [FTy] (famRelEntry (loApp1 SERet (LOVar Zero)) (loApp1 SERet (LOVar Zero)))
metaRuleFam MRelEntryCoer =
    piSorts [FTy, FTy] (famRelEntry (loApp2 SECoer (LOVar (Succ Zero)) (LOVar Zero)) (loApp2 SECoer (LOVar (Succ Zero)) (LOVar Zero)))
metaRuleFam MRelEntryCoerR =
    piSorts [FTy, FTy] (famRelEntry (loApp2 SECoerR (LOVar (Succ Zero)) (LOVar Zero)) (loApp2 SECoerR (LOVar (Succ Zero)) (LOVar Zero)))
metaRuleFam MRelEntryTypeR =
    piSorts [FTy] (famRelEntry (loApp1 SETypeR (LOVar Zero)) (loApp1 SETypeR (LOVar Zero)))
metaRuleFam MRelCtxNil =
    famRelCtx (synCon SCtxNil) (synCon SCtxNil)
metaRuleFam MRelCtxCons =
    piSorts
        [FEntry, FCtx, FEntry, FCtx]
        (lpi (famRelEntry (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (lpi (famRelCtx (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero))) (famRelCtx (loApp2 SCtxCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 SCtxCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))))
-- mkRetFun / galtTy / altTy
metaRuleFam MMkRetFunReqTrue =
    -- a:2 b:1 b':0
    -- p1: FreshFlagTy 0 b True
    -- p2: SubstTy 0 lowerRepl b b'
    piSorts
        [FTy, FTy, FTy]
        ( lpi
            (famFreshFlagTy (synCon SZero) (LOVar (Succ Zero)) (synCon SBoolTrue))
            ( lpi
                (famSubstTy (synCon SZero) (encConst ECLowerRepl) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)))
                (famMkRetFun (synCon SRequired) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (loApp3 STArr (encConst ECUnmatchableTy) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero)))))
            )
        )
metaRuleFam MMkRetFunReqFalse =
    -- a:1 b:0
    piSorts
        [FTy, FTy]
        (lpi (famFreshFlagTy (synCon SZero) (LOVar Zero) (synCon SBoolFalse)) (famMkRetFun (synCon SRequired) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp3 STPi (synCon SRequired) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)))))
metaRuleFam MMkRetFunSpec =
    piSorts [FTy, FTy] (famMkRetFun (synCon SSpecified) (LOVar (Succ Zero)) (LOVar Zero) (loApp3 STPi (synCon SSpecified) (LOVar (Succ Zero)) (LOVar Zero)))
metaRuleFam MMkRetFunInf =
    piSorts [FTy, FTy] (famMkRetFun (synCon SInferred) (LOVar (Succ Zero)) (LOVar Zero) (loApp3 STPi (synCon SInferred) (LOVar (Succ Zero)) (LOVar Zero)))
metaRuleFam MMkRetFunDict =
    piSorts [FTy, FTy] (famMkRetFun (synCon SDictionary) (LOVar (Succ Zero)) (LOVar Zero) (loApp3 STPi (synCon SDictionary) (LOVar (Succ Zero)) (LOVar Zero)))
metaRuleFam MGaltTyNil =
    piSorts [FArgs, FTy] (famGaltTy (synCon SSlotsNil) (LOVar (Succ Zero)) (LOVar Zero) (LOVar Zero))
metaRuleFam MGaltTyEx =
    -- k:7 slots:6 env:5 r:4 k':3 senv:2 sr:1 body:0
    -- p1: SubstParamsKindD 0 env k k'
    -- p2: ShiftArgs 0 env senv
    -- p3: ShiftTy 0 r sr
    -- p4: GaltTy slots (ArgTy (TVar 0) : senv) sr body
    piSorts
        [FKind, FSlots, FArgs, FTy, FKind, FArgs, FTy, FTy]
        ( lpi
            (famSubstParamsKindD (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))))
            ( lpi
                (famShiftArgs (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famShiftTy (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famGaltTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp2 SArgsCons (loApp1 SArgTy (loApp1 STVar (synCon SZero))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famGaltTy (loApp2 SSlotsCons (loApp1 SSEx (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STAll (encConst ECUnmatchableTy) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
metaRuleFam MGaltTyEq =
    -- l:9 rt:8 slots:7 env:6 r:5 l':4 rt':3 senv:2 sr:1 body:0
    piSorts
        [FTy, FTy, FSlots, FArgs, FTy, FTy, FTy, FArgs, FTy, FTy]
        ( lpi
            (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
            ( lpi
                (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famShiftArgs (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famShiftTy (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famGaltTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp2 SArgsCons (loApp1 SArgCo (loApp1 SCoVar (synCon SZero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famGaltTy (loApp2 SSlotsCons (loApp2 SSEq (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))))
                        )
                    )
                )
            )
        )
metaRuleFam MGaltTyEqR =
    -- l:9 rt:8 slots:7 env:6 r:5 l':4 rt':3 senv:2 sr:1 body:0
    piSorts
        [FTy, FTy, FSlots, FArgs, FTy, FTy, FTy, FArgs, FTy, FTy]
        ( lpi
            (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
            ( lpi
                (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famShiftArgs (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famShiftTy (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famGaltTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famGaltTy (loApp2 SSlotsCons (loApp2 SSEqR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))))
                        )
                    )
                )
            )
        )
metaRuleFam MGaltTyField =
    -- f:8 slots:7 env:6 r:5 f':4 senv:3 sr:2 body:1 res:0
    -- p1: SubstParamsD 0 env f f'
    -- p2: ShiftArgs 0 env senv
    -- p3: ShiftTy 0 r sr
    -- p4: GaltTy slots (ArgTy (TVar 0) : senv) sr body
    -- p5: MkRetFun Required f' body res
    piSorts
        [FBool, FTy, FSlots, FArgs, FTy, FTy, FArgs, FTy, FTy, FTy]
        ( lpi
            (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
            ( lpi
                (famShiftArgs (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famShiftTy (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famGaltTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp2 SArgsCons (loApp1 SArgTy (loApp1 STVar (synCon SZero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famMkRetFun (synCon SRequired) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famGaltTy (loApp2 SSlotsCons (loApp2 SSField (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        )
                    )
                )
            )
        )
metaRuleFam MAltTyNil =
    -- env:8 i:7 d:6 j:5 ts:4 r:3 acc:2 racc:1 sr:0
    -- p1: RevAppendTys acc [] racc
    -- p2: ShiftTy 0 r sr
    piSorts
        [FArgs, FTy, FNat, FNat, FTys, FTy, FTys, FTys, FTy]
        ( lpi
            (famRevAppendTys (LOVar (Succ (Succ Zero))) (synCon STysNil) (LOVar (Succ Zero)))
            ( lpi
                (famShiftTy (synCon SZero) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ Zero)))
                (famAltTy (synCon STysNil) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero)))))
            )
        )
metaRuleFam MAltTyCons =
    -- f:15 fs:14 env:13 i:12 d:11 j:10 ts:9 r:8 acc:7 f':6 senv:5 si:4 sts:3 sr:2 sacc:1 body:0
    -- Wait: we have 16 syntax vars + 7 premises = max index v22! Let's split cleanly with two extra locals (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))..v22 below.
    piSorts
        [FTy, FTys, FArgs, FTy, FNat, FNat, FTys, FTy, FTys, FTy, FArgs, FTy, FTys, FTy, FTys, FTy]
        ( lpi
            -- p1: SubstParamsD 0 env(13) f(15) f'(6)
            (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                -- p2 (+1): ShiftArgs 0 env(14) senv(6)
                (famShiftArgs (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                ( lpi
                    -- p3 (+2): ShiftTy 0 i(14) si(6)
                    (famShiftTy (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                    ( lpi
                        -- p4 (+3): ShiftTys 0 ts(12) sts(6)
                        (famShiftTys (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                        ( lpi
                            -- p5 (+4): ShiftTy 0 r(12) sr(6)
                            (famShiftTy (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                            ( lpi
                                -- p6 (+5): ShiftTys 0 acc(12) sacc(6)
                                (famShiftTys (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                                ( lpi
                                    -- p7 (+6): AltTy fs(20) (ArgTy (TVar 0) : senv(11)) si(10) d(17) j(16) sts(9) sr(8) (TVar 0 : sacc(7)) body(6)
                                    ( famAltTy
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))
                                        (loApp2 SArgsCons (loApp1 SArgTy (loApp1 STVar (synCon SZero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                                        (loApp2 STysCons (loApp1 STVar (synCon SZero)) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
                                    )
                                    -- res (+7): f=22, fs=21, env=20, i=19, d=18, j=17, ts=16, r=15, acc=14, f'=13, body=7
                                    ( famAltTy
                                        (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))
                                        (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))
                                        (loApp3 STPi (synCon SRequired) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

--------------------------------------------------------------------------------
-- Dependent Core judgment rules (reflected into DHCore.Dep.Typing)
--------------------------------------------------------------------------------

-- | First-order LF inference rules for Dependent Core typing, kinding, and coercions.
data JudgeRule
    = -- LookupEntry / LookupCon / LookupTy / TypeRetKind / FieldsOf / Neq / Apart (16)
      JEHere
    | JEThere
    | JLConHere
    | JLConThere
    | JLTyHere
    | JLTyThere
    | JTRKType
    | JTRKFun
    | JFieldsOfNil
    | JFieldsOfCons
    | JNeqZeroSucc
    | JNeqSuccZero
    | JNeqSuccSucc
    | JApartPro
    | JApartCon
    | JApartMatchMU
    | JApartMatchUM
    | -- WfKind (3)
      JWfKType
    | JWfKTy
    | JWfKFun
    | -- HasKind (15)
      JKVarT
    | JKVarTR
    | JKVarR
    | JKVarO
    | JKMatchability
    | JKArr
    | JKAll
    | JKPi
    | JKCoArr
    | JKCoArrR
    | JKConData
    | JKConNew
    | JKApp
    | JKPro
    | JKTm
    | -- KArgs / KFields / CoArgs (6)
      JKArgsNil
    | JKArgsCons
    | JKFieldsNil
    | JKFieldsCons
    | JCoArgsNil
    | JCoArgsCons
    | -- CoHas (10)
      JCRefl
    | JCSym
    | JCTrans
    | JCVar
    | JCCon
    | JCApp
    | JCPro
    | JCNthPro
    | JCArr
    | JCAll
    | -- RCoHas (8)
      JRCRefl
    | JRCVar
    | JRCSym
    | JRCTrans
    | JRCSub
    | JRCNew
    | JRCArr
    | JRCAll
    | -- SlotsOk / AltsOk / AltsROk (9)
      JSlotsNil
    | JSlotsEx
    | JSlotsEq
    | JSlotsEqR
    | JSlotsField
    | JAltsNil
    | JAltsCons
    | JAltsRNil
    | JAltsRCons
    | -- HasType (23)
      JTyVar
    | JTyVarR
    | JTyVarTR
    | JTyMatch
    | JTyLam
    | JTyLamR
    | JTyApp
    | JTyAppR
    | JTyTLam
    | JTyTApp
    | JTyCoLam
    | JTyCoLamR
    | JTyCoApp
    | JTyCoAppR
    | JTyCast
    | JTyCastR
    | JTyCon
    | JTyCaseMatch
    | JTyCase
    | JTyCaseR
    | JTyLet
    | JTyFix
    | JTyAbsurd
    deriving (Eq, Show)

-- | Ordered list of all 90 Dependent Core judgment rules.
allJudgeRules :: List JudgeRule
allJudgeRules = judgeRulesAt MkSigTag

judgeRulesAt :: SigTag -> List JudgeRule
judgeRulesAt MkSigTag =
    [ JEHere
    , JEThere
    , JLConHere
    , JLConThere
    , JLTyHere
    , JLTyThere
    , JTRKType
    , JTRKFun
    , JFieldsOfNil
    , JFieldsOfCons
    , JNeqZeroSucc
    , JNeqSuccZero
    , JNeqSuccSucc
    , JApartPro
    , JApartCon
    , JApartMatchMU
    , JApartMatchUM
    , JWfKType
    , JWfKTy
    , JWfKFun
    , JKVarT
    , JKVarTR
    , JKVarR
    , JKVarO
    , JKMatchability
    , JKArr
    , JKAll
    , JKPi
    , JKCoArr
    , JKCoArrR
    , JKConData
    , JKConNew
    , JKApp
    , JKPro
    , JKTm
    , JKArgsNil
    , JKArgsCons
    , JKFieldsNil
    , JKFieldsCons
    , JCoArgsNil
    , JCoArgsCons
    , JCRefl
    , JCSym
    , JCTrans
    , JCVar
    , JCCon
    , JCApp
    , JCPro
    , JCNthPro
    , JCArr
    , JCAll
    , JRCRefl
    , JRCVar
    , JRCSym
    , JRCTrans
    , JRCSub
    , JRCNew
    , JRCArr
    , JRCAll
    , JSlotsNil
    , JSlotsEx
    , JSlotsEq
    , JSlotsEqR
    , JSlotsField
    , JAltsNil
    , JAltsCons
    , JAltsRNil
    , JAltsRCons
    , JTyVar
    , JTyVarR
    , JTyVarTR
    , JTyMatch
    , JTyLam
    , JTyLamR
    , JTyApp
    , JTyAppR
    , JTyTLam
    , JTyTApp
    , JTyCoLam
    , JTyCoLamR
    , JTyCoApp
    , JTyCoAppR
    , JTyCast
    , JTyCastR
    , JTyCon
    , JTyCaseMatch
    , JTyCase
    , JTyCaseR
    , JTyLet
    , JTyFix
    , JTyAbsurd
    ]

-- | LF type of every Dependent Core judgment rule in 'coreSig'.
judgeRuleFam :: JudgeRule -> LFFam
-- LookupEntry / LookupCon / LookupTy / TypeRetKind / FieldsOf / Neq / Apart
judgeRuleFam JEHere =
    -- en:2 g:1 en':0 -> ShiftEntry 0 en en' -> LookupEntry (en : g) 0 en'
    piSorts [FEntry, FCtx, FEntry] (lpi (famShiftEntry (synCon SZero) (LOVar (Succ (Succ Zero))) (LOVar Zero)) (famLookupEntry (loApp2 SCtxCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (synCon SZero) (LOVar (Succ Zero))))
judgeRuleFam JEThere =
    -- b:4 g:3 x:2 en:1 en':0 -> LookupEntry g x en -> ShiftEntry 0 en en' -> LookupEntry (b : g) (S x) en'
    piSorts
        [FEntry, FCtx, FNat, FEntry, FEntry]
        ( lpi
            (famLookupEntry (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)))
            (lpi (famShiftEntry (synCon SZero) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (famLookupEntry (loApp2 SCtxCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero)))))
        )
judgeRuleFam JLConHere =
    piSorts [FCon, FCons] (famLookupCon (loApp2 SConsCons (LOVar (Succ Zero)) (LOVar Zero)) (synCon SZero) (LOVar (Succ Zero)))
judgeRuleFam JLConThere =
    -- c0:3 cs:2 i:1 c:0
    piSorts [FCon, FCons, FNat, FCon] (lpi (famLookupCon (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famLookupCon (loApp2 SConsCons (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (loApp1 SSucc (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
judgeRuleFam JLTyHere =
    piSorts [FTy, FTys] (famLookupTy (loApp2 STysCons (LOVar (Succ Zero)) (LOVar Zero)) (synCon SZero) (LOVar (Succ Zero)))
judgeRuleFam JLTyThere =
    piSorts [FTy, FTys, FNat, FTy] (lpi (famLookupTy (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famLookupTy (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (loApp1 SSucc (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
judgeRuleFam JTRKType =
    famTypeRetKind (synCon SKType)
judgeRuleFam JTRKFun =
    piSorts [FTy, FKind, FKind] (famTypeRetKind (loApp3 SKFun (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)))
judgeRuleFam JFieldsOfNil =
    famFieldsOf (synCon SSlotsNil) (synCon STysNil)
judgeRuleFam JFieldsOfCons =
    -- m:3 f:2 slots:1 fs:0
    piSorts [FBool, FTy, FSlots, FTys] (lpi (famFieldsOf (LOVar (Succ Zero)) (LOVar Zero)) (famFieldsOf (loApp2 SSlotsCons (loApp2 SSField (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero)))) (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))))
judgeRuleFam JNeqZeroSucc =
    piSorts [FNat] (famNeq (synCon SZero) (loApp1 SSucc (LOVar Zero)))
judgeRuleFam JNeqSuccZero =
    piSorts [FNat] (famNeq (loApp1 SSucc (LOVar Zero)) (synCon SZero))
judgeRuleFam JNeqSuccSucc =
    piSorts [FNat, FNat] (lpi (famNeq (LOVar (Succ Zero)) (LOVar Zero)) (famNeq (loApp1 SSucc (LOVar (Succ (Succ Zero)))) (loApp1 SSucc (LOVar (Succ Zero)))))
judgeRuleFam JApartPro =
    -- d1:7 i:6 ts1:5 fs1:4 d2:3 j:2 ts2:1 fs2:0
    piSorts
        [FNat, FNat, FTys, FTys, FNat, FNat, FTys, FTys]
        (lpi (famNeq (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ Zero)))) (famApart (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)))))
judgeRuleFam JApartCon =
    piSorts [FNat, FNat] (lpi (famNeq (LOVar (Succ Zero)) (LOVar Zero)) (famApart (loApp1 STCon (LOVar (Succ (Succ Zero)))) (loApp1 STCon (LOVar (Succ Zero)))))
judgeRuleFam JApartMatchMU =
    famApart (encConst ECMatchableTy) (encConst ECUnmatchableTy)
judgeRuleFam JApartMatchUM =
    famApart (encConst ECUnmatchableTy) (encConst ECMatchableTy)
-- WfKind
judgeRuleFam JWfKType =
    piSorts [FCtx] (famWfKind (LOVar Zero) (synCon SKType))
judgeRuleFam JWfKTy =
    piSorts [FCtx, FTy] (lpi (famHasKind (LOVar (Succ Zero)) (LOVar Zero) (synCon SKType)) (famWfKind (LOVar (Succ (Succ Zero))) (loApp1 SKTy (LOVar (Succ Zero)))))
judgeRuleFam JWfKFun =
    -- g:3 m:2 k1:1 k2:0
    piSorts
        [FCtx, FTy, FKind, FKind]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (loApp1 SKTy (synCon STMatchability)))
            ( lpi
                (famWfKind (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famWfKind (loApp2 SCtxCons (loApp1 SEType (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ Zero))))
                    (lpi (famTypeRetKind (LOVar (Succ (Succ (Succ Zero))))) (famWfKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 SKFun (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))))
                )
            )
        )
-- HasKind
judgeRuleFam JKVarT =
    -- g:2 x:1 k:0
    piSorts [FCtx, FNat, FKind] (lpi (famLookupEntry (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 SEType (LOVar Zero))) (famHasKind (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STVar (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
judgeRuleFam JKVarTR =
    piSorts [FCtx, FNat, FTy] (lpi (famLookupEntry (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 SETypeR (LOVar Zero))) (famHasKind (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STVar (LOVar (Succ (Succ Zero)))) (loApp1 SKTy (LOVar (Succ Zero)))))
judgeRuleFam JKVarR =
    piSorts [FCtx, FNat, FTy] (lpi (famLookupEntry (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 SERet (LOVar Zero))) (famHasKind (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STVar (LOVar (Succ (Succ Zero)))) (loApp1 SKTy (LOVar (Succ Zero)))))
judgeRuleFam JKVarO =
    piSorts [FCtx, FNat, FTy] (lpi (famLookupEntry (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 SETerm (LOVar Zero))) (famHasKind (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STVar (LOVar (Succ (Succ Zero)))) (loApp1 SKTy (LOVar (Succ Zero)))))
judgeRuleFam JKMatchability =
    piSorts [FCtx] (famHasKind (LOVar Zero) (synCon STMatchability) (synCon SKType))
judgeRuleFam JKArr =
    -- g:3 mf:2 a:1 b:0
    piSorts
        [FCtx, FTy, FTy, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (loApp1 SKTy (synCon STMatchability)))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (synCon SKType))
                (lpi (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))) (synCon SKType)) (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (synCon SKType)))
            )
        )
judgeRuleFam JKAll =
    -- g:3 mf:2 k:1 b:0
    piSorts
        [FCtx, FTy, FKind, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (loApp1 SKTy (synCon STMatchability)))
            ( lpi
                (famWfKind (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famHasKind (loApp2 SCtxCons (loApp1 SEType (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ Zero))) (synCon SKType))
                    (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (synCon SKType))
                )
            )
        )
judgeRuleFam JKPi =
    -- g:3 vis:2 a:1 b:0
    piSorts
        [FCtx, FRetVis, FTy, FTy]
        ( lpi
            (famMkRetFun (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero) (loApp3 STPi (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (synCon SKType))
                ( lpi
                    (famHasKind (loApp2 SCtxCons (loApp1 SERet (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ Zero))) (synCon SKType))
                    (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp3 STPi (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (synCon SKType))
                )
            )
        )
judgeRuleFam JKCoArr =
    -- g:5 t1:4 t2:3 b:2 k1:1 k2:0
    piSorts
        [FCtx, FTy, FTy, FTy, FKind, FKind]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ Zero)))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ Zero)))
                ( lpi
                    (famHasKind (loApp2 SCtxCons (loApp2 SECoer (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (synCon SKType))
                    (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (synCon SKType))
                )
            )
        )
judgeRuleFam JKCoArrR =
    -- g:3 t1:2 t2:1 b:0
    piSorts
        [FCtx, FTy, FTy, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (synCon SKType))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (synCon SKType))
                ( lpi
                    (famHasKind (loApp2 SCtxCons (loApp2 SECoerR (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ Zero))) (synCon SKType))
                    (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (synCon SKType))
                )
            )
        )
judgeRuleFam JKConData =
    -- g:5 d:4 ks:3 cs:2 dk:1 k:0
    -- p1: SigLookup d (MkDecl ks cs)
    -- p2: DeclKind ks dk
    -- p3: SubstParamsKindD 0 [] dk k
    piSorts
        [FCtx, FNat, FKinds, FCons, FKind, FKind]
        ( lpi
            (famSigLookup (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 SMkDecl (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))
            ( lpi
                (famDeclKind (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                (lpi (famSubstParamsKindD (synCon SZero) (synCon SArgsNil) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp1 STCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ Zero))))))
            )
        )
judgeRuleFam JKConNew =
    -- g:5 d:4 ks:3 rep:2 dk:1 k:0
    piSorts
        [FCtx, FNat, FKinds, FTy, FKind, FKind]
        ( lpi
            (famSigLookup (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 SMkNewDecl (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))
            ( lpi
                (famDeclKind (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))
                (lpi (famSubstParamsKindD (synCon SZero) (synCon SArgsNil) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp1 STCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ Zero))))))
            )
        )
judgeRuleFam JKApp =
    -- g:8 f:7 a:6 m:5 k1:4 k2:3 ua:2 ra:1 k':0
    -- p1: HasKind g f (KFun m k1 k2)
    -- p2: HasKind g a k1
    -- p3: TypeRetKind k2
    -- p4: Unreflect a ua
    -- p5: Reflect ua ra
    -- p6: SubstKind 0 (Repl ra (RANom (CoRefl unitBody)) ua) k2 k'
    piSorts
        [FCtx, FTy, FTy, FTy, FKind, FKind, FExpr, FTy, FKind]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 SKFun (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                ( lpi
                    (famTypeRetKind (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                    ( lpi
                        (famUnreflect (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        ( lpi
                            (famReflect (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                            ( lpi
                                (famSubstKind (synCon SZero) (loApp3 SRepl (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp1 SRANom (loApp1 SCoRefl (encConst ECUnitBody))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                                (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (loApp2 STApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                            )
                        )
                    )
                )
            )
        )
judgeRuleFam JKPro =
    -- g:11 d:10 i:9 ts:8 fs:7 ks:6 cs:5 slots:4 fts:3 rts:2 env:1 res:0
    -- p1: SigLookup d (MkDecl ks cs)
    -- p2: KArgs g ts ks []
    -- p3: LookupCon cs i (MkCon slots)
    -- p4: FieldsOf slots fts
    -- p5: RevAppendTys ts [] rts
    -- p6: TyArgs rts env
    -- p7: KFields g fs fts env
    -- p8: ApplyTyArgs (TCon d) ts res
    piSorts
        [FCtx, FNat, FNat, FTys, FTys, FKinds, FCons, FSlots, FTys, FTys, FArgs, FTy]
        ( lpi
            (famSigLookup (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp2 SMkDecl (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ( lpi
                (famKArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (synCon STysNil))
                ( lpi
                    (famLookupCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp1 SMkCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                    ( lpi
                        (famFieldsOf (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                        ( lpi
                            (famRevAppendTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (synCon STysNil) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                            ( lpi
                                (famTyArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                                ( lpi
                                    (famKFields (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                                    ( lpi
                                        (famApplyTyArgs (loApp1 STCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                                        (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) (loApp1 SKTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
judgeRuleFam JKTm =
    -- g:3 rg:2 e:1 a:0
    -- p1: RelCtx g rg
    -- p2: HasType rg e a
    -- p3: Reflect e (TTm e)
    piSorts
        [FCtx, FCtx, FExpr, FTy]
        ( lpi
            (famRelCtx (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famHasType (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)))
                (lpi (famReflect (LOVar (Succ (Succ (Succ Zero)))) (loApp1 STTm (LOVar (Succ (Succ (Succ Zero)))))) (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp1 STTm (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp1 SKTy (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
-- KArgs / KFields / CoArgs
judgeRuleFam JKArgsNil =
    piSorts [FCtx, FTys] (famKArgs (LOVar (Succ Zero)) (synCon STysNil) (synCon SKindsNil) (LOVar Zero))
judgeRuleFam JKArgsCons =
    -- g:7 t:6 ts:5 k:4 ks:3 env:2 aenv:1 k':0
    -- p1: TyArgs env aenv
    -- p2: SubstParamsKindD 0 aenv k k'
    -- p3: HasKind g t k'
    -- p4: KArgs g ts ks (t : env)
    piSorts
        [FCtx, FTy, FTys, FKind, FKinds, FTys, FArgs, FKind]
        ( lpi
            (famTyArgs (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)))
            ( lpi
                (famSubstParamsKindD (synCon SZero) (LOVar (Succ (Succ Zero))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ Zero)))
                ( lpi
                    (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ Zero))))
                    (lpi (famKArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))) (famKArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp2 SKindsCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                )
            )
        )
judgeRuleFam JKFieldsNil =
    piSorts [FCtx, FArgs] (famKFields (LOVar (Succ Zero)) (synCon STysNil) (synCon STysNil) (LOVar Zero))
judgeRuleFam JKFieldsCons =
    -- g:6 t:5 fs:4 ft:3 fts:2 env:1 ft':0
    -- p1: SubstParamsD 0 env ft ft'
    -- p2: HasKind g t (KTy ft')
    -- p3: KFields g fs fts (ArgTy t : env)
    piSorts
        [FCtx, FTy, FTys, FTy, FTys, FArgs, FTy]
        ( lpi
            (famSubstParamsD (synCon SZero) (LOVar (Succ Zero)) (LOVar (Succ (Succ (Succ Zero)))) (LOVar Zero))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp1 SKTy (LOVar (Succ Zero))))
                ( lpi
                    (famKFields (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 SArgsCons (loApp1 SArgTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ Zero))))))
                    (famKFields (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                )
            )
        )
judgeRuleFam JCoArgsNil =
    piSorts [FCtx] (famCoArgs (LOVar Zero) (synCon SCosNil) (synCon STysNil) (synCon STysNil))
judgeRuleFam JCoArgsCons =
    -- g:6 co:5 kos:4 t1:3 ts1:2 t2:1 ts2:0
    piSorts
        [FCtx, FCo, FCos, FTy, FTys, FTy, FTys]
        ( lpi
            (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
            ( lpi
                (famCoArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
                (famCoArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp2 SCosCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))
            )
        )
-- CoHas
judgeRuleFam JCRefl =
    -- g:2 t:1 k:0
    piSorts [FCtx, FTy, FKind] (lpi (famHasKind (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famCoHas (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SCoRefl (LOVar (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ (Succ Zero)))))
judgeRuleFam JCSym =
    -- g:3 co:2 t1:1 t2:0
    piSorts [FCtx, FCo, FTy, FTy] (lpi (famCoHas (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famCoHas (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp1 SCoSym (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ Zero)) (LOVar (Succ (Succ Zero)))))
judgeRuleFam JCTrans =
    -- g:5 c1:4 c2:3 t1:2 t2:1 t3:0
    piSorts
        [FCtx, FCo, FCo, FTy, FTy, FTy]
        (lpi (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (lpi (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp2 SCoTrans (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))))
judgeRuleFam JCVar =
    -- g:3 x:2 t1:1 t2:0
    piSorts [FCtx, FNat, FTy, FTy] (lpi (famLookupEntry (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (loApp2 SECoer (LOVar (Succ Zero)) (LOVar Zero))) (famCoHas (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp1 SCoVar (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))))
judgeRuleFam JCCon =
    -- g:8 d:7 kos:6 ts1:5 ts2:4 u1:3 u2:2 k1:1 k2:0
    piSorts
        [FCtx, FNat, FCos, FTys, FTys, FTy, FTy, FKind, FKind]
        ( lpi
            (famCoArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
            ( lpi
                (famApplyTyArgs (loApp1 STCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famApplyTyArgs (loApp1 STCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (loApp2 SCoCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                        )
                    )
                )
            )
        )
judgeRuleFam JCApp =
    -- g:8 c1:7 c2:6 f1:5 a1:4 f2:3 a2:2 k1:1 k2:0
    piSorts
        [FCtx, FCo, FCo, FTy, FTy, FTy, FTy, FKind, FKind]
        ( lpi
            (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))))
            ( lpi
                (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp2 STApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    (lpi (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp2 STApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero))))) (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (loApp2 SCoApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp2 STApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp2 STApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                )
            )
        )
judgeRuleFam JCPro =
    -- g:8 d:7 i:6 ts:5 kos:4 fs1:3 fs2:2 k1:1 k2:0
    piSorts
        [FCtx, FNat, FNat, FTys, FCos, FTys, FTys, FKind, FKind]
        ( lpi
            (famCoArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                    (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp4 SCoPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))))
                )
            )
        )
judgeRuleFam JCNthPro =
    -- g:12 co:11 d1:10 i1:9 ts1:8 fs1:7 d2:6 i2:5 ts2:4 fs2:3 k:2 f1:1 f2:0
    piSorts
        [FCtx, FCo, FNat, FNat, FTys, FTys, FNat, FNat, FTys, FTys, FNat, FTy, FTy]
        ( lpi
            (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp4 STPro (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
            ( lpi
                (famLookupTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
                (lpi (famLookupTy (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero)))) (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (loApp2 SCoNth (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
            )
        )
judgeRuleFam JCArr =
    -- g:7 mf:6 c1:5 c2:4 a1:3 a2:2 b1:1 b2:0
    piSorts
        [FCtx, FTy, FCo, FCo, FTy, FTy, FTy, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp1 SKTy (synCon STMatchability)))
            ( lpi
                (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))
                (lpi (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp3 SCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
judgeRuleFam JCAll =
    -- g:5 mf:4 k:3 c:2 b1:1 b2:0
    piSorts
        [FCtx, FTy, FKind, FCo, FTy, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp1 SKTy (synCon STMatchability)))
            ( lpi
                (famWfKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famCoHas (loApp2 SCtxCons (loApp1 SEType (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
                    (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 SCoAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero))))))
                )
            )
        )
-- RCoHas
judgeRuleFam JRCRefl =
    -- g:2 t:1 k:0
    piSorts [FCtx, FTy, FKind] (lpi (famHasKind (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famRCoHas (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SRCoRefl (LOVar (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ (Succ Zero)))))
judgeRuleFam JRCVar =
    piSorts [FCtx, FNat, FTy, FTy] (lpi (famLookupEntry (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (loApp2 SECoerR (LOVar (Succ Zero)) (LOVar Zero))) (famRCoHas (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp1 SRCoVar (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))))
judgeRuleFam JRCSym =
    piSorts [FCtx, FRCo, FTy, FTy] (lpi (famRCoHas (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famRCoHas (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp1 SRCoSym (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ Zero)) (LOVar (Succ (Succ Zero)))))
judgeRuleFam JRCTrans =
    piSorts
        [FCtx, FRCo, FRCo, FTy, FTy, FTy]
        (lpi (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (lpi (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp2 SRCoTrans (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))))))
judgeRuleFam JRCSub =
    piSorts [FCtx, FCo, FTy, FTy] (lpi (famCoHas (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)) (famRCoHas (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp1 SRCoSub (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))))
judgeRuleFam JRCNew =
    -- g:8 d:7 ts:6 ks:5 rep:4 lhs:3 rts:2 env:1 rhs:0
    -- p1: SigLookup d (MkNewDecl ks rep)
    -- p2: KArgs g ts ks []
    -- p3: ApplyTyArgs (TCon d) ts lhs
    -- p4: RevAppendTys ts [] rts
    -- p5: TyArgs rts env
    -- p6: SubstParamsD 0 env rep rhs
    piSorts
        [FCtx, FNat, FTys, FKinds, FTy, FTy, FTys, FArgs, FTy]
        ( lpi
            (famSigLookup (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp2 SMkNewDecl (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
            ( lpi
                (famKArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (synCon STysNil))
                ( lpi
                    (famApplyTyArgs (loApp1 STCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                    ( lpi
                        (famRevAppendTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (synCon STysNil) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        ( lpi
                            (famTyArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                            ( lpi
                                (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                                (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (loApp2 SRCoNew (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                            )
                        )
                    )
                )
            )
        )
judgeRuleFam JRCArr =
    piSorts
        [FCtx, FTy, FRCo, FRCo, FTy, FTy, FTy, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp1 SKTy (synCon STMatchability)))
            ( lpi
                (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))
                (lpi (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp3 SRCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp3 STArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
judgeRuleFam JRCAll =
    piSorts
        [FCtx, FTy, FKind, FRCo, FTy, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp1 SKTy (synCon STMatchability)))
            ( lpi
                (famWfKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famRCoHas (loApp2 SCtxCons (loApp1 SEType (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
                    (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 SRCoAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero))))))
                )
            )
        )
-- SlotsOk / AltsOk / AltsROk
judgeRuleFam JSlotsNil =
    piSorts [FCtx, FArgs] (famSlotsOk (LOVar (Succ Zero)) (synCon SSlotsNil) (synCon STysNil) (synCon SRArgsNil) (synCon SExprsNil) (LOVar Zero))
judgeRuleFam JSlotsEx =
    -- g:8 k:7 slots:6 x:5 xs:4 kos:3 es:2 env:1 k':0
    -- p1: SubstParamsKindD 0 env k k'
    -- p2: HasKind g x k'
    -- p3: SlotsOk g slots xs kos es (ArgTy x : env)
    piSorts
        [FCtx, FKind, FSlots, FTy, FTys, FRArgs, FExprs, FArgs, FKind]
        ( lpi
            (famSubstParamsKindD (synCon SZero) (LOVar (Succ Zero)) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar Zero))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ Zero)))
                ( lpi
                    (famSlotsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp2 SArgsCons (loApp1 SArgTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ Zero))))))
                    (famSlotsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp2 SSlotsCons (loApp1 SSEx (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp2 STysCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                )
            )
        )
judgeRuleFam JSlotsEq =
    -- g:10 l:9 rt:8 slots:7 xs:6 ko:5 kos:4 es:3 env:2 l':1 rt':0
    -- p1: SubstParamsD 0 env l l'
    -- p2: SubstParamsD 0 env rt rt'
    -- p3: CoHas g ko l' rt'
    -- p4: SlotsOk g slots xs kos es (ArgCo ko : env)
    piSorts
        [FCtx, FTy, FTy, FSlots, FTys, FCo, FRArgs, FExprs, FArgs, FTy, FTy]
        ( lpi
            (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ Zero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ Zero)))
            ( lpi
                (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ Zero)))
                ( lpi
                    (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
                    ( lpi
                        (famSlotsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SArgsCons (loApp1 SArgCo (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))))
                        (famSlotsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (loApp2 SSlotsCons (loApp2 SSEq (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp2 SRArgsCons (loApp1 SRANom (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                    )
                )
            )
        )
judgeRuleFam JSlotsEqR =
    -- g:10 l:9 rt:8 slots:7 xs:6 ko:5 kos:4 es:3 env:2 l':1 rt':0
    piSorts
        [FCtx, FTy, FTy, FSlots, FTys, FRCo, FRArgs, FExprs, FArgs, FTy, FTy]
        ( lpi
            (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ Zero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ Zero)))
            ( lpi
                (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ Zero)))
                ( lpi
                    (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
                    ( lpi
                        (famSlotsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        (famSlotsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (loApp2 SSlotsCons (loApp2 SSEqR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp2 SRArgsCons (loApp1 SRARep (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                    )
                )
            )
        )
judgeRuleFam JSlotsField =
    -- m:10 g:9 f:8 slots:7 xs:6 kos:5 e:4 es:3 env:2 f':1 re:0
    -- p1: SubstParamsD 0 env f f'
    -- p2: HasType g e f'
    -- p3: Reflect e re
    -- p4: SlotsOk g slots xs kos es (ArgTy re : env)
    piSorts
        [FBool, FCtx, FTy, FSlots, FTys, FRArgs, FExpr, FExprs, FArgs, FTy, FTy]
        ( lpi
            (famSubstParamsD (synCon SZero) (LOVar (Succ (Succ Zero))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ Zero)))
            ( lpi
                (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famReflect (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ Zero))))
                    ( lpi
                        (famSlotsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SArgsCons (loApp1 SArgTy (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))))
                        (famSlotsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (loApp2 SSlotsCons (loApp2 SSField (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                    )
                )
            )
        )
judgeRuleFam JAltsNil =
    piSorts [FCtx, FTys, FTy] (famAltsOk (LOVar (Succ (Succ Zero))) (synCon SExprsNil) (synCon SConsNil) (LOVar (Succ Zero)) (LOVar Zero))
judgeRuleFam JAltsCons =
    -- g:9 alt:8 alts:7 slots:6 cs:5 ts:4 r:3 rts:2 env:1 altT:0
    -- p1: RevAppendTys ts [] rts
    -- p2: TyArgs rts env
    -- p3: GaltTy slots env r altT
    -- p4: HasType g alt altT
    -- p5: AltsOk g alts cs ts r
    piSorts
        [FCtx, FExpr, FExprs, FSlots, FCons, FTys, FTy, FTys, FArgs, FTy]
        ( lpi
            (famRevAppendTys (LOVar (Succ (Succ (Succ (Succ Zero))))) (synCon STysNil) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famTyArgs (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famGaltTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ Zero))))
                    ( lpi
                        (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        ( lpi
                            (famAltsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                            (famAltsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (loApp2 SConsCons (loApp1 SMkCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                        )
                    )
                )
            )
        )
judgeRuleFam JAltsRNil =
    -- g:5 ts:4 i:3 d:2 j:1 r:0
    piSorts [FCtx, FTys, FTy, FNat, FNat, FTy] (famAltsROk (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (synCon SExprsNil) (synCon SConsNil) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))
judgeRuleFam JAltsRCons =
    -- g:13 alt:12 alts:11 slots:10 cs:9 ts:8 i:7 d:6 j:5 r:4 fs:3 rts:2 env:1 altT:0
    -- p1: FieldsOf slots(10) fs(3)
    -- p2 (+1): RevAppendTys ts(9) [] rts(3)
    -- p3 (+2): TyArgs rts(4) env(3)
    -- p4 (+3): AltTy fs(6) env(4) i(10) d(9) j(8) ts(11) r(7) [] altT(3)
    -- p5 (+4): HasType g(17) alt(16) altT(4)
    -- p6 (+5): AltsROk g(18) alts(16) cs(14) ts(13) i(12) d(11) (S j(10)) r(9)
    -- res (+6): AltsROk g(19) (alt(18):alts(17)) (MkCon slots(16):cs(15)) ts(14) i(13) d(12) j(11) r(10)
    piSorts
        [FCtx, FExpr, FExprs, FSlots, FCons, FTys, FTy, FNat, FNat, FTy, FTys, FTys, FArgs, FTy]
        ( lpi
            (famFieldsOf (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ Zero)))))
            ( lpi
                (famRevAppendTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (synCon STysNil) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famTyArgs (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famAltTy (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (synCon STysNil) (LOVar (Succ (Succ (Succ Zero)))))
                        ( lpi
                            (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            ( lpi
                                (famAltsROk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp1 SSucc (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
                                (famAltsROk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))) (loApp2 SExprsCons (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (loApp2 SConsCons (loApp1 SMkCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))
                            )
                        )
                    )
                )
            )
        )
-- HasType
judgeRuleFam JTyVar =
    piSorts [FCtx, FNat, FTy] (lpi (famLookupEntry (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 SETerm (LOVar Zero))) (famHasType (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SEVar (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
judgeRuleFam JTyVarR =
    piSorts [FCtx, FNat, FTy] (lpi (famLookupEntry (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 SERet (LOVar Zero))) (famHasType (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SEVar (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
judgeRuleFam JTyVarTR =
    piSorts [FCtx, FNat, FTy] (lpi (famLookupEntry (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (loApp1 SETypeR (LOVar Zero))) (famHasType (LOVar (Succ (Succ (Succ Zero)))) (loApp1 SEVar (LOVar (Succ (Succ Zero)))) (LOVar (Succ Zero))))
judgeRuleFam JTyMatch =
    piSorts [FCtx, FMatchFlag] (famHasType (LOVar (Succ Zero)) (loApp1 SEMatch (LOVar Zero)) (synCon STMatchability))
judgeRuleFam JTyLam =
    -- g:4 a:3 e:2 b:1 b':0
    -- p1: HasKind g a KType
    -- p2: HasType (ETerm a : g) e b
    -- p3: FreshFlagTy 0 b True
    -- p4: SubstTy 0 lowerRepl b b'
    piSorts
        [FCtx, FTy, FExpr, FTy, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (synCon SKType))
            ( lpi
                (famHasType (loApp2 SCtxCons (loApp1 SETerm (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famFreshFlagTy (synCon SZero) (LOVar (Succ (Succ (Succ Zero)))) (synCon SBoolTrue))
                    ( lpi
                        (famSubstTy (synCon SZero) (encConst ECLowerRepl) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp2 SELam (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 STArr (encConst ECUnmatchableTy) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
judgeRuleFam JTyLamR =
    -- g:5 vis:4 a:3 e:2 b:1 res:0
    -- p1: HasKind g a KType
    -- p2: HasKind (ERet a : g) b KType
    -- p3: HasType (ERet a : g) e b
    -- p4: MkRetFun vis a b res
    piSorts
        [FCtx, FRetVis, FTy, FExpr, FTy, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (synCon SKType))
            ( lpi
                (famHasKind (loApp2 SCtxCons (loApp1 SERet (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ Zero))) (synCon SKType))
                ( lpi
                    (famHasType (loApp2 SCtxCons (loApp1 SERet (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))
                    (lpi (famMkRetFun (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))) (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp3 SELamR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                )
            )
        )
judgeRuleFam JTyApp =
    -- g:5 f:4 e:3 mf:2 a:1 b:0
    piSorts
        [FCtx, FExpr, FExpr, FTy, FTy, FTy]
        ( lpi
            (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp3 STArr (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero)))
            (lpi (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero)))) (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp2 SEApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ Zero)))))
        )
judgeRuleFam JTyAppR =
    -- g:7 f:6 e:5 vis:4 a:3 b:2 re:1 res:0
    -- p1: HasType g f (TPi vis a b)
    -- p2: HasType g e a
    -- p3: Reflect e re
    -- p4: SubstTy 0 (Repl re (RANom (CoRefl unitBody)) e) b res
    piSorts
        [FCtx, FExpr, FExpr, FRetVis, FTy, FTy, FTy, FTy]
        ( lpi
            (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp3 STPi (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))))
            ( lpi
                (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                ( lpi
                    (famReflect (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famSubstTy (synCon SZero) (loApp3 SRepl (LOVar (Succ (Succ (Succ (Succ Zero))))) (loApp1 SRANom (loApp1 SCoRefl (encConst ECUnitBody))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (loApp2 SEApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    )
                )
            )
        )
judgeRuleFam JTyTLam =
    -- g:3 k:2 e:1 b:0
    piSorts
        [FCtx, FKind, FExpr, FTy]
        ( lpi
            (famWfKind (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
            ( lpi
                (famHasKind (loApp2 SCtxCons (loApp1 SEType (LOVar (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ Zero)) (synCon SKType))
                (lpi (famHasType (loApp2 SCtxCons (loApp1 SEType (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SETLam (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (loApp3 STAll (encConst ECUnmatchableTy) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))))))
            )
        )
judgeRuleFam JTyTApp =
    -- g:8 e:7 t:6 mf:5 k:4 b:3 ut:2 rt:1 res:0
    -- p1: HasType g e (TAll mf k b)
    -- p2: HasKind g t k
    -- p3: Unreflect t ut
    -- p4: Reflect ut rt
    -- p5: SubstTy 0 (Repl rt (RANom (CoRefl unitBody)) ut) b res
    piSorts
        [FCtx, FExpr, FTy, FTy, FKind, FTy, FExpr, FTy, FTy]
        ( lpi
            (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp3 STAll (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                ( lpi
                    (famUnreflect (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famReflect (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                        ( lpi
                            (famSubstTy (synCon SZero) (loApp3 SRepl (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (loApp1 SRANom (loApp1 SCoRefl (encConst ECUnitBody))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (loApp2 SETApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        )
                    )
                )
            )
        )
judgeRuleFam JTyCoLam =
    -- g:6 t1:5 t2:4 e:3 b:2 k1:1 k2:0
    piSorts
        [FCtx, FTy, FTy, FExpr, FTy, FKind, FKind]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ Zero)))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ Zero)))
                ( lpi
                    (famHasKind (loApp2 SCtxCons (loApp2 SECoer (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (synCon SKType))
                    ( lpi
                        (famHasType (loApp2 SCtxCons (loApp2 SECoer (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp3 SECoLam (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                    )
                )
            )
        )
judgeRuleFam JTyCoLamR =
    -- g:4 t1:3 t2:2 e:1 b:0
    piSorts
        [FCtx, FTy, FTy, FExpr, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (synCon SKType))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (synCon SKType))
                ( lpi
                    (famHasKind (loApp2 SCtxCons (loApp2 SECoerR (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ Zero))) (synCon SKType))
                    ( lpi
                        (famHasType (loApp2 SCtxCons (loApp2 SECoerR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))
                        (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp3 SECoLamR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                    )
                )
            )
        )
judgeRuleFam JTyCoApp =
    -- g:6 f:5 co:4 t1:3 t2:2 b:1 res:0
    piSorts
        [FCtx, FExpr, FCo, FTy, FTy, FTy, FTy]
        ( lpi
            (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (loApp3 STCoArr (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))))
            ( lpi
                (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstTy (synCon SZero) (loApp3 SRepl (encConst ECUnitBody) (loApp1 SRANom (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp1 SETy (encConst ECUnitBody))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
                    (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp2 SECoApp (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ Zero)))))
                )
            )
        )
judgeRuleFam JTyCoAppR =
    -- g:6 f:5 rco:4 t1:3 t2:2 b:1 res:0
    piSorts
        [FCtx, FExpr, FRCo, FTy, FTy, FTy, FTy]
        ( lpi
            (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (loApp3 STCoArrR (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))))
            ( lpi
                (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))
                ( lpi
                    (famSubstTy (synCon SZero) (loApp3 SRepl (encConst ECUnitBody) (loApp1 SRARep (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp1 SETy (encConst ECUnitBody))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))))
                    (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (loApp2 SECoAppR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ Zero)))))
                )
            )
        )
judgeRuleFam JTyCast =
    -- g:4 e:3 co:2 t1:1 t2:0
    piSorts
        [FCtx, FExpr, FCo, FTy, FTy]
        ( lpi
            (famHasType (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
            (lpi (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (lpi (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ Zero))) (synCon SKType)) (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp2 SECast (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))))
        )
judgeRuleFam JTyCastR =
    -- g:4 e:3 rco:2 t1:1 t2:0
    piSorts
        [FCtx, FExpr, FRCo, FTy, FTy]
        ( lpi
            (famHasType (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
            (lpi (famRCoHas (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (lpi (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ Zero))) (synCon SKType)) (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp2 SECastR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))))))
        )
judgeRuleFam JTyCon =
    -- g:13 d:12 i:11 ts:10 ord:9 xs:8 kos:7 es:6 ks:5 cs:4 slots:3 rts:2 env:1 res:0
    -- p1: SigLookup d(12) (MkDecl ks(5) cs(4))
    -- p2 (+1): LookupCon cs(5) i(12) (MkCon slots(4))
    -- p3 (+2): KArgs g(15) ts(12) ks(7) []
    -- p4 (+3): RevAppendTys ts(13) [] rts(5)
    -- p5 (+4): TyArgs rts(6) env(5)
    -- p6 (+5): SlotsOk g(18) slots(8) xs(13) kos(12) es(11) env(6)
    -- p7 (+6): SlotOrder slots(9) ord(15)
    -- p8 (+7): ApplyTyArgs (TCon d(19)) ts(17) res(7)
    -- res (+8): HasType g(21) (ECon d(20) i(19) ts(18) ord(17) xs(16) kos(15) es(14)) res(8)
    piSorts
        [FCtx, FNat, FNat, FTys, FSlotTags, FTys, FRArgs, FExprs, FKinds, FCons, FSlots, FTys, FArgs, FTy]
        ( lpi
            (famSigLookup (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (loApp2 SMkDecl (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))))
            ( lpi
                (famLookupCon (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (loApp1 SMkCon (LOVar (Succ (Succ (Succ (Succ Zero)))))))
                ( lpi
                    (famKArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (synCon STysNil))
                    ( lpi
                        (famRevAppendTys (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (synCon STysNil) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        ( lpi
                            (famTyArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                            ( lpi
                                (famSlotsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                                ( lpi
                                    (famSlotOrder (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
                                    ( lpi
                                        (famApplyTyArgs (loApp1 STCon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                                        (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))) (loApp7 SECon (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
judgeRuleFam JTyCaseMatch =
    -- g:4 e:3 r:2 m:1 u:0
    piSorts
        [FCtx, FExpr, FTy, FExpr, FExpr]
        ( lpi
            (famHasType (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))) (synCon STMatchability))
            ( lpi
                (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (synCon SKType))
                ( lpi
                    (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                    (lpi (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (loApp4 SECaseMatch (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                )
            )
        )
judgeRuleFam JTyCase =
    -- g:8 e:7 r:6 alts:5 d:4 ts:3 ks:2 cs:1 scrutTy:0
    -- p1: ApplyTyArgs (TCon d) ts scrutTy
    -- p2: HasType g e scrutTy
    -- p3: SigLookup d (MkDecl ks cs)
    -- p4: KArgs g ts ks []
    -- p5: HasKind g r KType
    -- p6: AltsOk g alts cs ts r
    piSorts
        [FCtx, FExpr, FTy, FExprs, FNat, FTys, FKinds, FCons, FTy]
        ( lpi
            (famApplyTyArgs (loApp1 STCon (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar Zero))
            ( lpi
                (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ Zero)))
                ( lpi
                    (famSigLookup (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SMkDecl (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famKArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (synCon STysNil))
                        ( lpi
                            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (synCon SKType))
                            (lpi (famAltsOk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (loApp3 SECase (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))
                        )
                    )
                )
            )
        )
judgeRuleFam JTyCaseR =
    -- g:11 i:10 e:9 co:8 r:7 alts:6 d:5 ts:4 ks:3 cs:2 scrutTy:1 re:0
    -- p1: ApplyTyArgs (TCon d(5)) ts(4) scrutTy(1)
    -- p2 (+1): HasType g(12) e(10) scrutTy(2)
    -- p3 (+2): HasKind g(13) i(12) (KTy scrutTy(3))
    -- p4 (+3): Reflect e(12) re(3)
    -- p5 (+4): CoHas g(15) co(12) i(14) re(4)
    -- p6 (+5): SigLookup d(10) (MkDecl ks(8) cs(7))
    -- p7 (+6): KArgs g(17) ts(10) ks(9) []
    -- p8 (+7): HasKind g(18) r(14) KType
    -- p9 (+8): AltsROk g(19) alts(14) cs(10) ts(12) i(18) d(13) 0 r(15)
    -- res (+9): HasType g(20) (ECaseR i(19) e(18) co(17) r(16) alts(15)) r(16)
    piSorts
        [FCtx, FTy, FExpr, FCo, FTy, FExprs, FNat, FTys, FKinds, FCons, FTy, FTy]
        ( lpi
            (famApplyTyArgs (loApp1 STCon (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ Zero)))
            ( lpi
                (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ Zero))))
                ( lpi
                    (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (loApp1 SKTy (LOVar (Succ (Succ (Succ Zero))))))
                    ( lpi
                        (famReflect (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ Zero)))))
                        ( lpi
                            (famCoHas (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            ( lpi
                                (famSigLookup (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp2 SMkDecl (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                                ( lpi
                                    (famKArgs (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (synCon STysNil))
                                    ( lpi
                                        (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (synCon SKType))
                                        ( lpi
                                            (famAltsROk (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) (synCon SZero) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
                                            (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))) (loApp5 SECaseR (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
judgeRuleFam JTyLet =
    -- g:5 a:4 e:3 b:2 r:1 r':0
    -- p1: HasKind g a KType
    -- p2: HasType g e a
    -- p3: HasType (ETerm a : g) b r
    -- p4: FreshFlagTy 0 r True
    -- p5: SubstTy 0 lowerRepl r r'
    piSorts
        [FCtx, FTy, FExpr, FExpr, FTy, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (synCon SKType))
            ( lpi
                (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                ( lpi
                    (famHasType (loApp2 SCtxCons (loApp1 SETerm (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ (Succ Zero)))))
                    ( lpi
                        (famFreshFlagTy (synCon SZero) (LOVar (Succ (Succ (Succ (Succ Zero))))) (synCon SBoolTrue))
                        ( lpi
                            (famSubstTy (synCon SZero) (encConst ECLowerRepl) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero))))))
                            (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (loApp3 SELet (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))))
                        )
                    )
                )
            )
        )
judgeRuleFam JTyFix =
    -- g:3 a:2 e:1 sa:0
    -- p1: HasKind g a KType
    -- p2: ShiftTy 0 a sa
    -- p3: HasType (ETerm a : g) e sa
    piSorts
        [FCtx, FTy, FExpr, FTy]
        ( lpi
            (famHasKind (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero))) (synCon SKType))
            ( lpi
                (famShiftTy (synCon SZero) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ Zero)))
                (lpi (famHasType (loApp2 SCtxCons (loApp1 SETerm (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ Zero)))) (LOVar (Succ (Succ Zero)))) (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (loApp2 SEFix (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ Zero)))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))))
            )
        )
judgeRuleFam JTyAbsurd =
    -- g:4 r:3 co:2 t1:1 t2:0
    piSorts
        [FCtx, FTy, FCo, FTy, FTy]
        ( lpi
            (famCoHas (LOVar (Succ (Succ (Succ (Succ Zero))))) (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero)) (LOVar Zero))
            (lpi (famApart (LOVar (Succ (Succ Zero))) (LOVar (Succ Zero))) (lpi (famHasKind (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (synCon SKType)) (famHasType (LOVar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (loApp2 SEAbsurd (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ Zero))))))) (LOVar (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
        )

--------------------------------------------------------------------------------
-- Assembled Core LF signature
--------------------------------------------------------------------------------

mapSynFams :: List SynRule -> List LFFam
mapSynFams [] = []
mapSynFams (r : rs) = synRuleFam r : mapSynFams rs

mapMetaFams :: List MetaRule -> List LFFam
mapMetaFams [] = []
mapMetaFams (r : rs) = metaRuleFam r : mapMetaFams rs

mapJudgeFams :: List JudgeRule -> List LFFam
mapJudgeFams [] = []
mapJudgeFams (r : rs) = judgeRuleFam r : mapJudgeFams rs

appendFams :: List LFFam -> List LFFam -> List LFFam
appendFams [] ys = ys
appendFams (x : xs) ys = x : appendFams xs ys

-- | Generate one LF signature lookup axiom per datatype or newtype declaration in @sig@.
sigDeclAxioms :: Nat -> Sig -> List LFFam
sigDeclAxioms _ [] = []
sigDeclAxioms d (decl : rest) = famSigLookup (encodeNat d) (encodeDecl decl) : sigDeclAxioms (Succ d) rest
