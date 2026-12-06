{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Runtime and proof-forcing tests for the Appendix C metatheory modules
("DHCore.Dep.AppendixC").
-}
module DepAppendixC (appendixCTests) where

import DHCore.Dep.AppendixC
import DHCore.Dep.Check (checkClosed, wfSig)
import DHCore.Dep.Context (Insert (..), Is (..), NoCoer (..), Relax (..))
import DHCore.Dep.EraseThm (ReflectStep (..), ReflectSteps (..))
import DHCore.Dep.EraseThm.Step (RStep (..), eraseTerm)
import DHCore.Dep.Eval (Progress (..))
import DHCore.Dep.Force (derivSize, kindSize, rcoSize)
import DHCore.Dep.Fresh (FreshCo (..), FreshE (..), FreshK (..), FreshRCo (..), FreshTy (..), FreshTys (..), Neq (..))
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Par (ParNom (..), ParRep (..), ParRoleArgs (..), ParsNom (..))
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..))
import DHCore.Dep.Step (Step (..), Value (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Subst (Hit (..), SubstAt (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Ty (..),
    unreflect,
 )
import DHCore.Dep.Typing (
    CoHas (..),
    Con (..),
    Decl (..),
    Entry (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    Lookup (..),
    LookupEntry (..),
    RCoHas (..),
    RuntimeType (..),
    Sig,
    Slot (..),
    SlotsOk (..),
    WfKind (..),
 )
import DHCore.Dep.Untyped (U (..))
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (ltZeroSucc)
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Count entries in a 'WfCtx' derivation to force the full tree.
wfCtxSize :: WfCtx sig g -> Int
wfCtxSize EmptyCtx = 1
wfCtxSize (ExtendCtx _ g) = 1 + wfCtxSize g

-- | Count steps in a 'Star' derivation to force the full tree.
starSize :: Star r a b -> Int
starSize StarRefl = 1
starSize (StarStep _ rest) = 1 + starSize rest

-- | Count nodes in a 'ScopedRTerm' derivation.
scopedRTermSize :: ScopedRTerm n r -> Int
scopedRTermSize (SRVar _) = 1
scopedRTermSize (SRLam b) = 1 + scopedRTermSize b
scopedRTermSize (SRApp f a) = 1 + scopedRTermSize f + scopedRTermSize a
scopedRTermSize (SRBox b) = 1 + scopedRTermSize b
scopedRTermSize (SRUnbox e) = 1 + scopedRTermSize e
scopedRTermSize (SRCoLam b) = 1 + scopedRTermSize b
scopedRTermSize (SRCoApp e) = 1 + scopedRTermSize e
scopedRTermSize (SRCon es) = 1 + scopedRTermsSize es
scopedRTermSize (SRCase e alts) = 1 + scopedRTermSize e + scopedRTermsSize alts
scopedRTermSize (SRCaseR e alts) = 1 + scopedRTermSize e + scopedRTermsSize alts
scopedRTermSize (SRCaseLit e arms def) = 1 + scopedRTermSize e + scopedRTermsSize arms + scopedRTermSize def
scopedRTermSize (SRLet a b) = 1 + scopedRTermSize a + scopedRTermSize b
scopedRTermSize (SRFix e) = 1 + scopedRTermSize e
scopedRTermSize SRLit = 1
scopedRTermSize SRAbsurd = 1

scopedRTermsSize :: ScopedRTerms n rs -> Int
scopedRTermsSize SRsNil = 1
scopedRTermsSize (SRsCons r rs) = 1 + scopedRTermSize r + scopedRTermsSize rs

-- | Count nodes in a 'ScopedU' derivation.
scopedUSize :: ScopedU n u -> Int
scopedUSize (SUVar _) = 1
scopedUSize SULit = 1
scopedUSize SUVis = 1
scopedUSize (SULam b) = 1 + scopedUSize b
scopedUSize (SUApp f a) = 1 + scopedUSize f + scopedUSize a
scopedUSize (SUPack w x) = 1 + scopedUSize w + scopedUSize x
scopedUSize (SUOpen p b) = 1 + scopedUSize p + scopedUSize b
scopedUSize (SUCon as) = 1 + scopedUsSize as
scopedUSize (SUNode as) = 1 + scopedUsSize as
scopedUSize (SUTyApp f a) = 1 + scopedUSize f + scopedUSize a
scopedUSize (SUBind b) = 1 + scopedUSize b
scopedUSize (SUNom u) = 1 + scopedUSize u
scopedUSize (SUCase s alts) = 1 + scopedUSize s + scopedUsSize alts
scopedUSize (SUCaseLit e arms def) = 1 + scopedUSize e + scopedUsSize arms + scopedUSize def
scopedUSize (SUCaseR s alts) = 1 + scopedUSize s + scopedUsSize alts
scopedUSize (SUFam args) = 1 + scopedUsSize args
scopedUSize (SUFix b) = 1 + scopedUSize b

scopedUsSize :: ScopedUs n us -> Int
scopedUsSize SUsNil = 1
scopedUsSize (SUsCons u us) = 1 + scopedUSize u + scopedUsSize us

-- | Test C.83 counterexample: untyped step exists while checker rejects and erasures diverge.
testC83 :: Bool
testC83 =
    case c83UntypedStep of
        STBeta ->
            isNothing (checkClosed [] c83BadExpr)
                && eraseTerm c83BadExpr /= eraseTerm c83BadExpr'

-- | Test C.5, C.6(6), C.10(6), C.35(6), and C.36(6) context lemmas.
testContextLemmas :: Bool
testContextLemmas =
    let idemOk =
            case relIdem [ECoer TMatchability TMatchability, ETerm TMatchability, EType KType] of
                Refl -> True
        wg :: WfCtx [] [ETerm TMatchability, EType (KTy TMatchability)]
        wg = ExtendCtx (TermEntry (LiftedResult KMatchability)) (ExtendCtx (TypeEntry (WfKTy KMatchability)) EmptyCtx)
        rxOk = wfCtxSize (rxWfCtx (RSame (RRel RNil)) wg) == 3
        wgBase :: WfCtx [] [ETerm TMatchability]
        wgBase = ExtendCtx (TermEntry (LiftedResult KMatchability)) EmptyCtx
        wkZero = wfCtxSize (wfCtxWk [] Zero [ETerm TMatchability] InsZ (TypeEntry WfKType) wgBase) == 3
        wkSucc = wfCtxSize (wfCtxWk [] (Succ Zero) [ETerm TMatchability] (InsS InsZ) (TypeEntry WfKType) wgBase) == 3
        wgDep :: WfCtx [] [ETerm (TVar Zero), EType KType]
        wgDep = ExtendCtx (TermEntry (LiftedResult (KVarT EHere))) (ExtendCtx (TypeEntry WfKType) EmptyCtx)
        subType =
            wfCtxSize
                ( wfCtxSubst
                    []
                    (Succ Zero)
                    [ETerm (TVar Zero), EType KType]
                    [ETerm TMatchability]
                    (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))))
                    (unreflect TMatchability)
                    (SS (Is Zero) (HitType (Is TMatchability) KMatchability) (SZ (Is (EType KType)) (HitType (Is TMatchability) KMatchability)))
                    wgDep
                )
                == 2
        wgCo :: WfCtx [] [ETerm TMatchability, ECoer TMatchability TMatchability]
        wgCo = ExtendCtx (TermEntry (LiftedResult KMatchability)) (ExtendCtx (NomEntry KMatchability KMatchability) EmptyCtx)
        subCo =
            wfCtxSize
                ( wfCtxSubst
                    []
                    (Succ Zero)
                    [ETerm TMatchability, ECoer TMatchability TMatchability]
                    [ETerm TMatchability]
                    (RANom (CoRefl TMatchability))
                    (ETy (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
                    (SS (Is Zero) (HitCoer (Is (CoRefl TMatchability)) CRefl) (SZ (Is (ECoer TMatchability TMatchability)) (HitCoer (Is (CoRefl TMatchability)) CRefl)))
                    wgCo
                )
                == 2
     in idemOk && rxOk && wkZero && wkSucc && subType && subCo

type SRedex = UApp (ULam (UVar Zero)) (UCon Zero Zero [])
type SVal = UCon Zero Zero []
type ARedex = UApp (ULam (UVar Zero)) (UVar Zero)
type AVal = UVar Zero
type AgeSig = [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]

-- | Test C.52 two-sided nominal and representational multi-step parallel substitution.
testParExt :: Bool
testParExt =
    let psNom :: Star (ParNom []) SRedex SVal
        psNom = StarStep (PNBeta PNVar (PNCon PNNil)) StarRefl
        paNom :: Star (ParNom []) ARedex AVal
        paNom = StarStep (PNBeta PNVar PNVar) StarRefl
        nomOk =
            starSize
                ( starNomSubst2
                    Zero
                    (UApp (ULam (UVar Zero)) (UCon Zero Zero []))
                    (UApp (ULam (UVar Zero)) (UVar Zero))
                    (UVar Zero)
                    psNom
                    paNom
                )
                == 3
        joinNomOk =
            case joinNomSubst2
                Zero
                (UApp (ULam (UVar Zero)) (UCon Zero Zero []))
                (UCon Zero Zero [])
                (UApp (ULam (UVar Zero)) (UVar Zero))
                (UVar Zero)
                (MkJoin psNom StarRefl)
                (MkJoin paNom StarRefl) of
                MkJoin l r -> starSize l >= 1 && starSize r >= 1
        paRep :: Star (ParRep AgeSig [[], []]) (UNode Zero (Succ Zero) []) (UNode Zero Zero [])
        paRep = StarStep (PRNew Refl (LThere LHere) Refl PRANil) StarRefl
        psNomAge :: Star (ParNom AgeSig) SRedex SVal
        psNomAge = StarStep (PNBeta PNVar (PNCon PNNil)) StarRefl
        repOk =
            starSize
                ( starRepSubst2
                    [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                    [[], []]
                    Zero
                    (UApp (ULam (UVar Zero)) (UCon Zero Zero []))
                    (UNode Zero (Succ Zero) [])
                    (UNode Zero Zero [])
                    psNomAge
                    paRep
                )
                == 3
        joinRepOk =
            case joinRepSubst2
                [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [[], []]
                Zero
                (UApp (ULam (UVar Zero)) (UCon Zero Zero []))
                (UCon Zero Zero [])
                (UNode Zero (Succ Zero) [])
                (UNode Zero Zero [])
                (MkJoin psNomAge StarRefl)
                (MkJoin paRep StarRefl) of
                MkJoin l r -> starSize l >= 1 && starSize r >= 1
     in nomOk && joinNomOk && repOk && joinRepOk

-- | Test C.11 unconditional structural strengthening (including uninhabited coercion binders).
testStrengthen :: Bool
testStrengthen =
    let dInBad :: HasType AgeSig [ECoer TMatchability (TCon Zero)] (EMatch Matchable) TMatchability
        dInBad = TyMatch
        tyOk =
            case tyStrengthen
                [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                Zero
                []
                (EMatch Matchable)
                InsZ
                FEEMatch
                dInBad of
                StrengthenedTy (Is e0) (Is a0) Refl Refl d0 ->
                    e0 == EMatch Matchable && a0 == TMatchability && derivSize d0 > 0
        hkInBad :: HasKind AgeSig [ECoer TMatchability (TCon Zero)] TMatchability KType
        hkInBad = KMatchability
        hkOk =
            case kindStrengthen
                [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                Zero
                []
                TMatchability
                InsZ
                FTyTMatchability
                hkInBad of
                StrengthenedKind (Is t0) (Is k0) Refl Refl hk0 ->
                    t0 == TMatchability && k0 == KType && kindSize hk0 > 0
        coInTy :: CoHas AgeSig [EType KType] (CoRefl TMatchability) TMatchability TMatchability
        coInTy = CRefl
        coOk =
            case coStrengthen
                [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                Zero
                []
                (CoRefl TMatchability)
                InsZ
                (FCoCoRefl FTyTMatchability)
                coInTy of
                StrengthenedCo (Is c0) (Is l0) (Is r0) Refl Refl Refl _ ->
                    c0 == CoRefl TMatchability && l0 == TMatchability && r0 == TMatchability
        rcoInTy :: RCoHas AgeSig [EType KType] (RCoNew (Succ Zero) []) (TCon (Succ Zero)) (TCon Zero)
        rcoInTy = RCNew (LThere LHere) KArgsNil
        rcoOk =
            case rcoStrengthen
                [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                Zero
                []
                (RCoNew (Succ Zero) [])
                InsZ
                (FRCoRCoNew TysNil)
                rcoInTy of
                StrengthenedRCo (Is rco0) (Is l0) (Is r0) Refl Refl Refl d0 ->
                    rco0 == RCoNew (Succ Zero) [] && l0 == TCon (Succ Zero) && r0 == TCon Zero && rcoSize d0 > 0
        wg2 :: WfCtx AgeSig [ETerm TMatchability, EType KType]
        wg2 = ExtendCtx (TermEntry (LiftedResult KMatchability)) (ExtendCtx (TypeEntry WfKType) EmptyCtx)
        ctxOk =
            wfCtxSize
                ( wfCtxStrengthen
                    [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                    (Succ Zero)
                    [ETerm TMatchability]
                    [ETerm TMatchability, EType KType]
                    (InsS InsZ)
                    wg2
                )
                == 2
        stOk =
            case stepStrengthen
                [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                Zero
                (ETApp (ETLam KType (EMatch Matchable)) TMatchability)
                (FEETApp (FEETLam FKKType FEEMatch) FTyTMatchability)
                (STBeta :: Step AgeSig (ETApp (ETLam KType (EMatch Matchable)) TMatchability) (EMatch Matchable)) of
                StrengthenedStep (Is _) (Is e0') Refl Refl STBeta -> e0' == EMatch Matchable
     in tyOk && hkOk && coOk && rcoOk && ctxOk && stOk

-- | Test C.12 scoping extraction and the pre-11c raw coercion counterexample.
testScoping :: Bool
testScoping =
    let pre11cOk = derivSize unscopedExprTyped > 0 && isNothing (I.elaborateE Zero Zero unscopedExpr)
        dOpen :: HasType AgeSig [EType KType] (ELam (TVar Zero) (EVar Zero)) (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))
        dOpen = TyLam (KVarT EHere) (TyVar EHere) (FTyVar (NeqLt ltZeroSucc))
        rtOk =
            scopedRTermSize
                ( eraseTermScoped
                    [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                    [EType KType]
                    (ELam (TVar Zero) (EVar Zero))
                    dOpen
                )
                == 2
        wg :: WfCtx AgeSig [EType KType]
        wg = ExtendCtx (TypeEntry WfKType) EmptyCtx
        uOk =
            case tyScopedU
                [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [EType KType]
                (ELam (TVar Zero) (EVar Zero))
                wg
                dOpen of
                TyScopedU se sa -> scopedUSize se > 0 && scopedUSize sa > 0
        ctxOk =
            case wfCtxScopedU
                [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [EType KType]
                wg of
                CtxScopedCons (SEType sk) CtxScopedNil -> scopedUSize sk > 0
        sigOk = case wfSig [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)] of
            Nothing -> False
            Just ws -> case (sigDeclScoped ws LHere, sigDeclScoped ws (LThere LHere)) of
                (DeclScopedData KINil (CICons SINil (CICons (SIField _ SINil) CINil)), DeclScopedNew KINil _) -> True
     in pre11cOk && rtOk && uOk && ctxOk && sigOk

-- | Test C.20 parts 1 and 2 unconditional syntactic determinacy.
testDeterminacy :: Bool
testDeterminacy =
    let hk1, hk2 :: HasKind AgeSig [] (TCon Zero) KType
        hk1 = KCon LHere
        hk2 = KCon LHere
        kOk = case kindUnique hk1 hk2 of Refl -> True
        d1, d2 :: HasType AgeSig [EType KType] (ELam (TVar Zero) (EVar Zero)) (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))
        d1 = TyLam (KVarT EHere) (TyVar EHere) (FTyVar (NeqLt ltZeroSucc))
        d2 = TyLam (KVarT EHere) (TyVar EHere) (FTyVar (NeqLt ltZeroSucc))
        tOk = case tyUnique d1 d2 of Refl -> True
        c1, c2 :: CoHas AgeSig [] (CoRefl (TCon Zero)) (TCon Zero) (TCon Zero)
        c1 = CRefl
        c2 = CRefl
        cOk = case coUnique c1 c2 of CoEndsEq Refl Refl -> True
        r1, r2 :: RCoHas AgeSig [] (RCoNew (Succ Zero) []) (TCon (Succ Zero)) (TCon Zero)
        r1 = RCNew (LThere LHere) KArgsNil
        r2 = RCNew (LThere LHere) KArgsNil
        rOk = case rcoUnique r1 r2 of CoEndsEq Refl Refl -> True
     in kOk && tOk && cOk && rOk

-- | Test C.75 canonical forms, C.78 open progress, and C.86 open erasure in non-empty IrrelOnly.
testOpenEval :: Bool
testOpenEval =
    case wfSig [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)] of
        Nothing -> False
        Just ws ->
            let io :: IrrelOnly [EType KType]
                io = IOType IONil
                nc :: NoCoer [EType KType]
                nc = irrelNoCoer io
                dOpenId :: HasType AgeSig [EType KType] (ELam (TVar Zero) (EVar Zero)) (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))
                dOpenId = TyLam (KVarT EHere) (TyVar EHere) (FTyVar (NeqLt ltZeroSucc))
                cfArrOk =
                    case canonicalForms
                        [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        nc
                        CHArr
                        (ELam (TVar Zero) (EVar Zero))
                        VLam
                        dOpenId of
                        CFArr CanonArrLam -> True
                        _ -> False
                cfConOk =
                    case canonicalForms
                        [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        nc
                        (CHCon (Is Zero) (Is []) LHere)
                        (ECon Zero Zero [] [] [] [] [])
                        (VCon ReadyEnd)
                        (TyCon LHere LHere KArgsNil SlotsNil) of
                        CFCon (CanonCon ReadyEnd) -> True
                cfMatchOk =
                    case canonicalForms
                        [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        nc
                        CHMatch
                        (EMatch Matchable)
                        VMatch
                        TyMatch of
                        CFMatch CanonMatch -> True
                        _ -> False
                cfPrimOk =
                    case canonicalForms
                        [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        nc
                        CHPrim
                        (ELit (LWord BZero))
                        VLit
                        TyLit of
                        CFPrim (CanonPrim Refl) -> True
                        _ -> False
                progValOk =
                    case openProgress
                        [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        io
                        (ELam (TVar Zero) (EVar Zero))
                        dOpenId of
                        Done VLam -> True
                        _ -> False
                dOpenRedex ::
                    HasType
                        AgeSig
                        [EType KType]
                        (ETApp (ETLam KType (ELam (TVar (Succ Zero)) (EVar Zero))) (TVar Zero))
                        (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))
                dOpenRedex =
                    TyTApp
                        ( TyTLam
                            WfKType
                            (KArr (KTm TyMatch Refl) (KVarT (EThere EHere)) (KVarT (EThere EHere)))
                            (TyLam (KVarT (EThere EHere)) (TyVar EHere) (FTyVar (NeqLt ltZeroSucc)))
                        )
                        (KVarT EHere)
                progStepOk =
                    case openProgress
                        [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        io
                        (ETApp (ETLam KType (ELam (TVar (Succ Zero)) (EVar Zero))) (TVar Zero))
                        dOpenRedex of
                        Next e' STBeta -> e' == ELam (TVar Zero) (EVar Zero)
                        _ -> False
                tdnbOk =
                    case openTypesDoNotBlock
                        [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        io
                        (ETApp (ETLam KType (ELam (TVar (Succ Zero)) (EVar Zero))) (TVar Zero))
                        dOpenRedex
                        RSUnbox of
                        ReflectOne e' STBeta Refl -> e' == ELam (TVar Zero) (EVar Zero)
                        _ -> False
                reflOk =
                    case openReflectSteps
                        [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        io
                        (ETApp (ETLam KType (ELam (TVar (Succ Zero)) (EVar Zero))) (TVar Zero))
                        dOpenRedex
                        (StarStep RSUnbox StarRefl) of
                        ReflectSteps e' ss Refl -> e' == ELam (TVar Zero) (EVar Zero) && starSize ss == 2
                eraseStepsOk =
                    starSize
                        ( openEraseSteps
                            [MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                            [EType KType]
                            ws
                            nc
                            (ETApp (ETLam KType (ELam (TVar (Succ Zero)) (EVar Zero))) (TVar Zero))
                            dOpenRedex
                            (StarStep STBeta StarRefl)
                        )
                        == 2
             in cfArrOk && cfConOk && cfMatchOk && cfPrimOk && progValOk && progStepOk && tdnbOk && reflOk && eraseStepsOk

-- | All Appendix C metatheory tests.
appendixCTests :: List (Tuple2 String Bool)
appendixCTests =
    [ ("Appendix C.83 untyped counterexample steps while rejected and erasures diverge", testC83)
    , ("Appendix C.5/C.6(6)/C.10(6)/C.35(6)/C.36(6) context lemmas force cleanly", testContextLemmas)
    , ("Appendix C.52 two-sided nominal and representational ParStar/Join substitution", testParExt)
    , ("Appendix C.11 unconditional structural strengthening across all judgments", testStrengthen)
    , ("Appendix C.12 erased/signature scoping and pre-11c raw coercion counterexample", testScoping)
    , ("Appendix C.20(1-2) unconditional syntactic determinacy of kind/ty/co/rco", testDeterminacy)
    , ("Appendix C.75/C.78/C.86 canonical forms, open progress, and open reflection in IrrelOnly", testOpenEval)
    ]
