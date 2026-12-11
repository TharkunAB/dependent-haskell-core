{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Runtime and proof-forcing tests for the Appendix C metatheory modules
("DHCore.Dep.AppendixC").
-}
module DepAppendixC (appendixCTests) where

import DHCore.Dep.AppendixC
import DHCore.Dep.Check (CheckRoles (NoRoles), Checked (..), checkClosed, stepOf, wfSig)
import DHCore.Dep.Complete (ClosedFunSpine (..))
import DHCore.Dep.Context (Insert (..), Is (..), NoCoer (..), Relax (..))
import DHCore.Dep.EraseThm.Step (RStep (..), RTerm (RApp, RLam), eraseTerm)
import DHCore.Dep.Family.Pattern (FamilyMode (..))
import DHCore.Dep.Force (coSize, derivSize, kindSize, rcoSize, runtimeTypeSize)
import DHCore.Dep.Fresh (Neq (..), fCoCoRefl, fEEMatch, fEETApp, fEETLam, fKKTy, fKKType, fRCoRCoNew, fTyTCon, fTyTMatchability, fTyTMultMany, fTyTTm, fTyVar, fTysNil)
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Linear.TypedUsage (checkTypedUsageClosed)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Par (ParNom (..), ParRep (..), ParRoleArgs (..), ParsNom (..))
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..))
import DHCore.Dep.Roles (HasLeastRoles (..), inferLeastRoles)
import DHCore.Dep.ScopedSelector.OpenReflect (ReflectOpen (..), reflectOpenStep)
import DHCore.Dep.Sig (FieldsOf (..), lookupAlgInd)
import DHCore.Dep.Step (Step (..), Value (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Subst (Hit (..), SubstAt (..))
import DHCore.Dep.Syntax (
    Co (..),
    ExistsFlag (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    TermMode (..),
    Ty (..),
    reflect,
    unreflect,
 )
import DHCore.Dep.Typing (
    CoArgs (..),
    CoHas (..),
    Con (..),
    Decl (..),
    Entry (..),
    FieldsOf (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    KFields (..),
    Lookup (..),
    LookupEntry (..),
    RCoHas (..),
    RuntimeType (..),
    Sig,
    Slot (..),
    SlotsOk (..),
    TypeRetKind (..),
    WfKind (..),
    WfKinds (..),
    lookupAlgInd,
 )
import DHCore.Dep.Untyped (U (..))
import Data.Fin.Dependent (Fin (..))
import Data.Maybe (isJust, isNothing)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (ltZeroSucc)
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), inspect)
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
scopedRTermSize (SRIntAdd a b) = 1 + scopedRTermSize a + scopedRTermSize b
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
scopedUSize (SUIntAdd a b) = 1 + scopedUSize a + scopedUSize b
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
                    (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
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
                    (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                    (SS (Is Zero) (HitCoer (Is (CoRefl TMatchability)) (CRefl KMatchability)) (SZ (Is (ECoer TMatchability TMatchability)) (HitCoer (Is (CoRefl TMatchability)) (CRefl KMatchability))))
                    wgCo
                )
                == 2
     in idemOk && rxOk && wkZero && wkSucc && subType && subCo

type SRedex = UApp (ULam (UVar Zero)) (UCon Zero Zero [])
type SVal = UCon Zero Zero []
type ARedex = UApp (ULam (UVar Zero)) (UVar Zero)
type AVal = UVar Zero
type AgeSig = [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]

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
                    [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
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
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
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
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                Zero
                []
                (EMatch Matchable)
                InsZ
                (fEEMatch Matchable)
                dInBad of
                StrengthenedTy (Is e0) (Is a0) Refl Refl d0 ->
                    e0 == EMatch Matchable && a0 == TMatchability && derivSize d0 > 0
        hkInBad :: HasKind AgeSig [ECoer TMatchability (TCon Zero)] TMatchability KType
        hkInBad = KMatchability
        hkOk =
            case kindStrengthen
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                Zero
                []
                TMatchability
                InsZ
                fTyTMatchability
                hkInBad of
                StrengthenedKind (Is t0) (Is k0) Refl Refl hk0 ->
                    t0 == TMatchability && k0 == KType && kindSize hk0 > 0
        coInTy :: CoHas AgeSig [EType KType] (CoRefl TMatchability) TMatchability TMatchability
        coInTy = CRefl KMatchability
        coOk =
            case coStrengthen
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                Zero
                []
                (CoRefl TMatchability)
                InsZ
                (fCoCoRefl fTyTMatchability)
                coInTy of
                StrengthenedCo (Is c0) (Is l0) (Is r0) Refl Refl Refl _ ->
                    c0 == CoRefl TMatchability && l0 == TMatchability && r0 == TMatchability
        rcoInTy :: RCoHas AgeSig [EType KType] (RCoNew (Succ Zero) []) (TCon (Succ Zero)) (TCon Zero)
        rcoInTy = RCNew (LThere LHere) KArgsNil
        rcoOk =
            case rcoStrengthen
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                Zero
                []
                (RCoNew (Succ Zero) [])
                InsZ
                (fRCoRCoNew (Succ Zero) fTysNil)
                rcoInTy of
                StrengthenedRCo (Is rco0) (Is l0) (Is r0) Refl Refl Refl d0 ->
                    rco0 == RCoNew (Succ Zero) [] && l0 == TCon (Succ Zero) && r0 == TCon Zero && rcoSize d0 > 0
        wg2 :: WfCtx AgeSig [ETerm TMatchability, EType KType]
        wg2 = ExtendCtx (TermEntry (LiftedResult KMatchability)) (ExtendCtx (TypeEntry WfKType) EmptyCtx)
        ctxOk =
            wfCtxSize
                ( wfCtxStrengthen
                    [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                    (Succ Zero)
                    [ETerm TMatchability]
                    [ETerm TMatchability, EType KType]
                    (InsS InsZ)
                    wg2
                )
                == 2
        stOk =
            case stepStrengthen
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                Zero
                []
                (ETApp (ETLam ModeP KType (EMatch Matchable)) TMatchability)
                (InsZ :: Insert Zero (EType KType) [] [EType KType])
                (fEETApp (fEETLam ModeP fKKType (fEEMatch Matchable)) fTyTMatchability)
                (STBeta :: Step AgeSig [EType KType] (ETApp (ETLam ModeP KType (EMatch Matchable)) TMatchability) (EMatch Matchable)) of
                StrengthenedStep (Is _) (Is e0') Refl Refl STBeta -> e0' == EMatch Matchable
     in tyOk && hkOk && coOk && rcoOk && ctxOk && stOk

-- | Test C.12 scoping extraction.
testScoping :: Bool
testScoping =
    let dOpen :: HasType AgeSig [EType KType] (ELam ModeP TMultMany (TVar Zero) (EVar Zero)) (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))
        dOpen = TyLam KMultMany (KVarT EHere) (TyVar EHere) (fTyVar (Succ Zero) (NeqLt ltZeroSucc))
        rtOk =
            scopedRTermSize
                ( eraseTermScoped
                    [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                    [EType KType]
                    (ELam ModeP TMultMany (TVar Zero) (EVar Zero))
                    dOpen
                )
                == 2
        wg :: WfCtx AgeSig [EType KType]
        wg = ExtendCtx (TypeEntry WfKType) EmptyCtx
        uOk =
            case tyScopedU
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [EType KType]
                (ELam ModeP TMultMany (TVar Zero) (EVar Zero))
                wg
                dOpen of
                TyScopedU se sa -> scopedUSize se > 0 && scopedUSize sa > 0
        ctxOk =
            case wfCtxScopedU
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [EType KType]
                wg of
                CtxScopedCons (SEType sk) CtxScopedNil -> scopedUSize sk > 0
        sigOk = case wfSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)] of
            Nothing -> False
            Just ws -> case (sigDeclScoped ws LHere, sigDeclScoped ws (LThere LHere)) of
                (DeclScopedData KINil (CICons SINil (CICons (SIField _ _ SINil) CINil)), DeclScopedNew KINil _) -> True
     in rtOk && uOk && ctxOk && sigOk

-- | Test C.20 parts 1 and 2 unconditional syntactic determinacy.
testDeterminacy :: Bool
testDeterminacy =
    let hk1, hk2 :: HasKind AgeSig [] (TCon Zero) KType
        hk1 = KCon LHere
        hk2 = KCon LHere
        kOk = case kindUnique hk1 hk2 of Refl -> True
        d1, d2 :: HasType AgeSig [EType KType] (ELam ModeP TMultMany (TVar Zero) (EVar Zero)) (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))
        d1 = TyLam KMultMany (KVarT EHere) (TyVar EHere) (fTyVar (Succ Zero) (NeqLt ltZeroSucc))
        d2 = TyLam KMultMany (KVarT EHere) (TyVar EHere) (fTyVar (Succ Zero) (NeqLt ltZeroSucc))
        tOk = case tyUnique d1 d2 of Refl -> True
        c1, c2 :: CoHas AgeSig [] (CoRefl (TCon Zero)) (TCon Zero) (TCon Zero)
        c1 = CRefl hk1
        c2 = CRefl hk2
        cOk = case coUnique c1 c2 of CoEndsEq Refl Refl -> True
        r1, r2 :: RCoHas AgeSig [] (RCoNew (Succ Zero) []) (TCon (Succ Zero)) (TCon Zero)
        r1 = RCNew (LThere LHere) KArgsNil
        r2 = RCNew (LThere LHere) KArgsNil
        rOk = case rcoUnique r1 r2 of CoEndsEq Refl Refl -> True
     in kOk && tOk && cOk && rOk

-- | Test C.75 canonical forms, C.78 open progress, and C.86 open erasure in non-empty IrrelOnly.
testOpenEval :: Bool
testOpenEval =
    case wfSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)] of
        Nothing -> False
        Just ws ->
            let io :: IrrelOnly [EType KType]
                io = IOType IONil
                nc :: NoCoer [EType KType]
                nc = irrelNoCoer io
                dOpenId :: HasType AgeSig [EType KType] (ELam ModeP TMultMany (TVar Zero) (EVar Zero)) (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))
                dOpenId = TyLam KMultMany (KVarT EHere) (TyVar EHere) (fTyVar (Succ Zero) (NeqLt ltZeroSucc))
                cfArrOk =
                    case canonicalForms
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        nc
                        CHArr
                        (ELam ModeP TMultMany (TVar Zero) (EVar Zero))
                        VLam
                        dOpenId of
                        CFArr CanonArrLam -> True
                        _ -> False
                cfConOk =
                    case canonicalForms
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        nc
                        (CHCon (Is Zero) (Is []) LHere)
                        (ECon Zero Zero [] [] [] [] [])
                        (VCon ReadyEnd)
                        (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) of
                        CFCon (CanonCon ReadyEnd) -> True
                cfMatchOk =
                    case canonicalForms
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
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
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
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
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        io
                        (ELam ModeP TMultMany (TVar Zero) (EVar Zero))
                        dOpenId of
                        OSDone VLam -> True
                        _ -> False
                dOpenRedex ::
                    HasType
                        AgeSig
                        [EType KType]
                        (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar (Succ Zero)) (EVar Zero))) (TVar Zero))
                        (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))
                dOpenRedex =
                    TyTApp
                        ( TyTLam
                            WfKType
                            (KArr (KTm TyMatch Refl) KMultMany (KVarT (EThere EHere)) (KVarT (EThere EHere)))
                            (TyLam KMultMany (KVarT (EThere EHere)) (TyVar EHere) (fTyVar (Succ (Succ Zero)) (NeqLt ltZeroSucc)))
                        )
                        (KVarT EHere)
                progStepOk =
                    case openProgress
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        io
                        (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar (Succ Zero)) (EVar Zero))) (TVar Zero))
                        dOpenRedex of
                        OSNext e' STBeta -> e' == ELam ModeP TMultMany (TVar Zero) (EVar Zero)
                        _ -> False
                tdnbOk =
                    case openTypesDoNotBlock
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        io
                        (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar (Succ Zero)) (EVar Zero))) (TVar Zero))
                        dOpenRedex
                        RSUnbox of
                        OpenReflectOne e' STBeta Refl -> e' == ELam ModeP TMultMany (TVar Zero) (EVar Zero)
                        _ -> False
                reflOk =
                    case openReflectSteps
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [EType KType]
                        ws
                        io
                        (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar (Succ Zero)) (EVar Zero))) (TVar Zero))
                        dOpenRedex
                        (StarStep RSUnbox StarRefl) of
                        OpenReflectSteps e' ss Refl -> e' == ELam ModeP TMultMany (TVar Zero) (EVar Zero) && starSize ss == 2
                eraseStepsOk =
                    starSize
                        ( openEraseSteps
                            [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                            [EType KType]
                            ws
                            (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar (Succ Zero)) (EVar Zero))) (TVar Zero))
                            dOpenRedex
                            (StarStep STBeta StarRefl)
                        )
                        == 2
             in cfArrOk && cfConOk && cfMatchOk && cfPrimOk && progValOk && progStepOk && tdnbOk && reflOk && eraseStepsOk

-- | Count arguments in a 'KArgs' derivation to force the full tree.
kargsSize :: KArgs sig g ts ks env -> Int
kargsSize KArgsNil = 1
kargsSize (KArgsCons hk rest) = 1 + kindSize hk + kargsSize rest

-- | Count entries in a 'TeleVecOk' derivation to force the full tree.
teleVecSize :: TeleVecOk sig g vs ds -> Int
teleVecSize TVNil = 1
teleVecSize (TVAll hk rest) = 1 + kindSize hk + teleVecSize rest
teleVecSize (TVPi hk rest) = 1 + kindSize hk + teleVecSize rest
teleVecSize (TVCoer hc rest) = 1 + coSize hc + teleVecSize rest

-- | Keep the projection of a scoped kind in a telescope proof.
scopedKind :: forall {d :: Nat} {n :: Nat}. foreach (k :: I.Kind (I.Bounds d n)) -> I.ImageK (I.Bounds d n) (I.forgetK k)
scopedKind k = I.ImageK (Is k) Refl

-- | Signature with Nat (0), 1-parameter Box (1), and 1-parameter open family Id (2).
type BoxFamSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]
    , MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]]
    , MkFamilyDecl [KType] OpenEquations []
    ]

-- | Test C.7 and C.8 subcontext-returning variable and coercion lookup lemmas.
testSubcontextLookup :: Bool
testSubcontextLookup =
    let wg4 ::
            WfCtx
                AgeSig
                [ ETerm (TVar (Succ (Succ Zero)))
                , ECoer (TVar (Succ Zero)) (TCon Zero)
                , EType (KTy (TVar Zero))
                , EType KType
                ]
        wg4 =
            ExtendCtx
                (TermEntry (LiftedResult (KVarT (EThere (EThere EHere)))))
                ( ExtendCtx
                    (NomEntry (KVarT (EThere EHere)) (KCon LHere))
                    ( ExtendCtx
                        (TypeEntry (WfKTy (KVarT EHere)))
                        (ExtendCtx (TypeEntry WfKType) EmptyCtx)
                    )
                )
        tyVarOk =
            case lookupTypeVarSubctx
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [ ETerm (TVar (Succ (Succ Zero)))
                , ECoer (TVar (Succ Zero)) (TCon Zero)
                , EType (KTy (TVar Zero))
                , EType KType
                ]
                (Succ (Succ Zero))
                wg4
                (EThere (EThere EHere)) of
                SubctxTypeVar (Is g0) (Is k0) suf _ Refl wk0 _ wg0 _ ->
                    g0 == [EType KType]
                        && k0 == KTy (TVar Zero)
                        && wfCtxSize wg0 == 2
                        && case weakenFromSuffix
                            [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                            (Succ (Succ (Succ Zero)))
                            g0
                            [ ETerm (TVar (Succ (Succ Zero)))
                            , ECoer (TVar (Succ Zero)) (TCon Zero)
                            , EType (KTy (TVar Zero))
                            , EType KType
                            ]
                            (EType k0)
                            suf
                            (TypeEntry wk0) of
                            TypeEntry _ -> True
        coVarOk =
            case lookupCoerVarSubctx
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [ ETerm (TVar (Succ (Succ Zero)))
                , ECoer (TVar (Succ Zero)) (TCon Zero)
                , EType (KTy (TVar Zero))
                , EType KType
                ]
                (Succ Zero)
                wg4
                (EThere EHere) of
                SubctxCoerVar (Is g0) (Is a0) (Is b0) _ _ Refl Refl ka0 kb0 kaRel0 kbRel0 wg0 _ ->
                    g0 == [EType (KTy (TVar Zero)), EType KType]
                        && a0 == TVar (Succ Zero)
                        && b0 == TCon Zero
                        && kindSize ka0 > 0
                        && kindSize kb0 > 0
                        && kindSize kaRel0 > 0
                        && kindSize kbRel0 > 0
                        && wfCtxSize wg0 == 3
        tmVarOk =
            case lookupTermVarSubctx
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [ ETerm (TVar (Succ (Succ Zero)))
                , ECoer (TVar (Succ Zero)) (TCon Zero)
                , EType (KTy (TVar Zero))
                , EType KType
                ]
                Zero
                wg4
                EHere of
                SubctxTermVar (Is g0) (Is a0) _ _ Refl rt0 rtRel0 wg0 _ ->
                    g0 == [ECoer (TVar (Succ Zero)) (TCon Zero), EType (KTy (TVar Zero)), EType KType]
                        && a0 == TVar (Succ (Succ Zero))
                        && runtimeTypeSize rt0 > 0
                        && runtimeTypeSize rtRel0 > 0
                        && wfCtxSize wg0 == 4
        wgRep :: WfCtx AgeSig [ECoerR (TPrim PInt) (TPrim PInt), ECoerR (TCon (Succ Zero)) (TCon Zero)]
        wgRep =
            ExtendCtx
                (RepPrimEntry Refl)
                (ExtendCtx (RepEntry (KCon (LThere LHere)) (KCon LHere)) EmptyCtx)
        repPrimOk =
            case lookupRepVarSubctx
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [ECoerR (TPrim PInt) (TPrim PInt), ECoerR (TCon (Succ Zero)) (TCon Zero)]
                Zero
                wgRep
                EHere of
                SubctxRepPrim (Is g0) _ _ Refl Refl Refl wg0 _ ->
                    g0 == [ECoerR (TCon (Succ Zero)) (TCon Zero)] && wfCtxSize wg0 == 2
                SubctxRepLifted _ _ _ _ _ _ _ _ _ _ _ _ _ -> False
        repLiftOk =
            case lookupRepVarSubctx
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [ECoerR (TPrim PInt) (TPrim PInt), ECoerR (TCon (Succ Zero)) (TCon Zero)]
                (Succ Zero)
                wgRep
                (EThere EHere) of
                SubctxRepLifted (Is g0) (Is a0) (Is b0) _ _ Refl Refl ka0 kb0 _ _ wg0 _ ->
                    g0 == []
                        && a0 == TCon (Succ Zero)
                        && b0 == TCon Zero
                        && kindSize ka0 > 0
                        && kindSize kb0 > 0
                        && wfCtxSize wg0 == 1
                SubctxRepPrim _ _ _ _ _ _ _ _ -> False
     in tyVarOk && coVarOk && tmVarOk && repPrimOk && repLiftOk

-- | Test C.39 identity telescopes, C.24–C.26 heterogeneous vector snoc, and C.32 instantiation.
testTelescopes :: Bool
testTelescopes =
    let wfDepKs :: WfKinds AgeSig [] [KType, KTy (TCon Zero), KTy (TVar (Succ Zero))]
        wfDepKs =
            WfKindsCons
                WfKType
                (scopedKind I.KType)
                ( WfKindsCons
                    (WfKTy (KCon LHere))
                    (scopedKind (I.KTy (I.TCon Zero)))
                    ( WfKindsCons
                        (WfKTy (KVarT (EThere EHere)))
                        (scopedKind (I.KTy (I.TVar (FS FZ))))
                        WfKindsNil
                    )
                )
        c39Ok =
            let ka =
                    idTelescopeKArgs
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [KType, KTy (TCon Zero), KTy (TVar (Succ Zero))]
                        wfDepKs
                kaIn =
                    idTelescopeKArgsIn
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                        [ETerm TMatchability]
                        [KType, KTy (TCon Zero), KTy (TVar (Succ Zero))]
                        wfDepKs
             in domVars (lenKinds [KType, KTy (TCon Zero), KTy (TVar (Succ Zero))]) == [TVar (Succ (Succ Zero)), TVar (Succ Zero), TVar Zero]
                    && kargsSize ka > 3
                    && kargsSize kaIn > 3
        c39DeclOk =
            case wfSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]], MkFamilyDecl [KType] OpenEquations []] of
                Nothing -> False
                Just ws ->
                    kindSize
                        ( idDeclAppKind
                            [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]], MkFamilyDecl [KType] OpenEquations []]
                            []
                            (Succ Zero)
                            [KType]
                            ws
                            (LThere LHere)
                        )
                        > 0
                        && kindSize
                            ( idFamilyAppKind
                                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]], MkFamilyDecl [KType] OpenEquations []]
                                []
                                (Succ (Succ Zero))
                                [KType]
                                ws
                                (LThere (LThere LHere))
                            )
                            > 0
        -- Heterogeneous snoc (C.24–C.26): [TeleAll, TelePi, TeleCo]
        v1 =
            teleVecSnocAll
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                []
                []
                ModeP
                (TTm (EMatch Unmatchable))
                KType
                (TCon Zero)
                TVNil
                (KCon LHere)
        v2 =
            teleVecSnocPi
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                [TVTy (TCon Zero)]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType]
                ModeP
                Specified
                TMultMany
                (TVar Zero)
                (TPro Zero Zero [] [])
                v1
                (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil)
        v3 =
            teleVecSnocCo
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                [TVTy (TCon Zero), TVTy (TPro Zero Zero [] [])]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero)]
                (TVar (Succ Zero))
                (TCon Zero)
                (CoRefl (TCon Zero))
                v2
                (CRefl (KCon LHere))
        snocOk = teleVecSize v3 > 4
        -- Heterogeneous C.32 instantiation with non-trivial nominal coercion CoVar Zero : TCon Zero ~ TMatchability
        tcvMixed ::
            TeleCoVecOk
                AgeSig
                [ECoer (TCon Zero) TMatchability]
                [TCInst (CoVar Zero), TCInstR (CoGRefl (TPro Zero Zero [] []) (CoVar Zero)), TCCoInst (CoRefl (TCon Zero)) (CoRefl TMatchability)]
                [TVTy (TCon Zero), TVTy (TPro Zero Zero [] []), TVCo (CoRefl (TCon Zero))]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                [TVTy TMatchability, TVTy (TTm (ECast (ECon Zero Zero [] [] [] [] []) (CoVar Zero))), TVCo (CoRefl TMatchability)]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
        tcvMixed =
            TCVAll
                (CVar EHere)
                (KCon LHere)
                KMatchability
                ( TCVPi
                    (CGRefl (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil) (CVar EHere) (KTm (TyCast (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) (CVar EHere) KMatchability) Refl))
                    (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil)
                    (KTm (TyCast (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) (CVar EHere) KMatchability) Refl)
                    (TCVCoer (CRefl (KCon LHere)) (CRefl KMatchability) TCVNil)
                )
        dInst =
            teleInstCo
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [ECoer (TCon Zero) TMatchability]
                (CoRefl (teleTy [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))] (TVar (Succ (Succ Zero)))))
                [TCInst (CoVar Zero), TCInstR (CoGRefl (TPro Zero Zero [] []) (CoVar Zero)), TCCoInst (CoRefl (TCon Zero)) (CoRefl TMatchability)]
                [TVTy (TCon Zero), TVTy (TPro Zero Zero [] []), TVCo (CoRefl (TCon Zero))]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                (TVar (Succ (Succ Zero)))
                [TVTy TMatchability, TVTy (TTm (ECast (ECon Zero Zero [] [] [] [] []) (CoVar Zero))), TVCo (CoRefl TMatchability)]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                (TVar (Succ (Succ Zero)))
                (CRefl (KAll (KTm TyMatch Refl) WfKType (KPi Refl KMultMany (KVarT EHere) (KCoArr (KVarT (EThere EHere)) (KVarT (EThere EHere)) (KVarT (EThere (EThere EHere)))))))
                tcvMixed
        dReflInst =
            teleInstCo
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (CoRefl (teleTy [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TCon Zero)] (TVar (Succ (Succ Zero)))))
                (reflTeleCoArgs [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TCon Zero)] [TVTy (TCon Zero), TVTy (TPro Zero Zero [] []), TVCo (CoRefl (TCon Zero))])
                [TVTy (TCon Zero), TVTy (TPro Zero Zero [] []), TVCo (CoRefl (TCon Zero))]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TCon Zero)]
                (TVar (Succ (Succ Zero)))
                [TVTy (TCon Zero), TVTy (TPro Zero Zero [] []), TVCo (CoRefl (TCon Zero))]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TCon Zero)]
                (TVar (Succ (Succ Zero)))
                (CRefl (KAll (KTm TyMatch Refl) WfKType (KPi Refl KMultMany (KVarT EHere) (KCoArr (KVarT (EThere EHere)) (KCon LHere) (KVarT (EThere (EThere EHere)))))))
                (teleCoVecRefl [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TCon Zero)] [TVTy (TCon Zero), TVTy (TPro Zero Zero [] []), TVCo (CoRefl (TCon Zero))] v3)
        dKArgsInst =
            kargsInstCo
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                [ECoer (TCon Zero) TMatchability]
                (CoRefl (teleTy (kindsToTele (TTm (EMatch Unmatchable)) [KType]) (TVar Zero)))
                (TTm (EMatch Unmatchable))
                (TTm (EMatch Unmatchable))
                [CoVar Zero]
                [TCon Zero]
                [KType]
                (TVar Zero)
                [TMatchability]
                [KType]
                (TVar Zero)
                (CRefl (KAll (KTm TyMatch Refl) WfKType (KVarT EHere)))
                (CoArgsCons (CVar EHere) CoArgsNil)
                (KArgsCons (KCon LHere) KArgsNil)
                (KArgsCons KMatchability KArgsNil)
        c32Ok =
            coSize dInst > 3
                && coSize dReflInst > 3
                && coSize dKArgsInst > 1
                && teleVecSize (teleCoVecLeft tcvMixed) > 4
                && teleVecSize (teleCoVecRight tcvMixed) > 4
     in c39Ok && c39DeclOk && snocOk && c32Ok

-- | Test C.76 value types, VCastR classification, newtype counterexample, and head consistency.
testValueTypes :: Bool
testValueTypes =
    let vtLamOk =
            case bareValueType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (ELam ModeP TMultMany TMatchability (EVar Zero))
                BVLam
                (TyLam KMultMany KMatchability (TyVar EHere) fTyTMatchability) of
                VTArr -> True
        vtLamRUnusedOk =
            case bareValueType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (ELamR ModeP Required TMultMany TMatchability (EMatch Matchable))
                BVLamR
                (TyLamR KMultMany KMatchability KMatchability TyMatch) of
                VTArr -> True
        vtLamRKeptOk =
            case bareValueType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (ELamR ModeP Specified TMultMany TMatchability (EMatch Matchable))
                BVLamR
                (TyLamR KMultMany KMatchability KMatchability TyMatch) of
                VTPi -> True
        vtTLamOk =
            case bareValueType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (ETLam ModeP KType (EMatch Matchable))
                BVTLam
                (TyTLam WfKType KMatchability TyMatch) of
                VTAll -> True
        vtCoLamOk =
            case bareValueType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (ECoLam TMatchability TMatchability (EMatch Matchable))
                BVCoLam
                (TyCoLam KMatchability KMatchability KMatchability TyMatch) of
                VTCoArr -> True
        vtCoLamROk =
            case bareValueType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (ECoLamR TMatchability TMatchability (EMatch Matchable))
                BVCoLamR
                (TyCoLamR KMatchability KMatchability KMatchability TyMatch) of
                VTCoArrR -> True
        vtLitOk =
            case bareValueType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (ELit (LWord BZero))
                BVLit
                TyLit of
                VTPrim -> True
        vtConOk =
            case bareValueType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (ECon Zero Zero [] [] [] [] [])
                (BVCon ReadyEnd)
                (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) of
                VTData (Is d) (Is ts) _ -> d == Zero && ts == []
        vtMatchOk =
            case bareValueType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (EMatch Matchable)
                BVMatch
                TyMatch of
                VTMatchability -> True
        vtPackOk =
            case bareValueType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                []
                (EPack (TExists ExplicitExists KType (TVar Zero)) TMatchability (EMatch Matchable))
                (BVPack VMatch)
                (TyPack (KExists WfKType (KVarT EHere)) KMatchability TyMatch) of
                VTExists -> True
        castResultOk =
            case valueType
                [MkNewDecl [] (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability)]
                []
                newtypeFnVal
                newtypeFnIsValue
                newtypeFnHasType of
                CoercedFromValueTy (Is t1) _ VTArr dr ->
                    t1 == TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability && rcoSize dr > 0
                IsValueTy _ -> False
        joinRepOk =
            case wfSig [MkNewDecl [] (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability)] of
                Nothing -> False
                Just ws -> case inferLeastRoles [MkNewDecl [] (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability)] ws of
                    HasLeastRoles rt lr ->
                        case valueTypeJoinRep
                            [MkNewDecl [] (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability)]
                            rt
                            []
                            newtypeFnVal
                            ws
                            lr
                            NCNil
                            newtypeFnIsValue
                            newtypeFnHasType of
                            ValueTypeJoinRep _ VTArr (MkJoin l r) -> starSize l >= 1 && starSize r >= 1
                            ValueTypeJoinRep _ _ _ -> False
        consistOk =
            case wfSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)] of
                Nothing -> False
                Just ws -> case inferLeastRoles [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)] ws of
                    HasLeastRoles rt lr ->
                        case closedValueTyRepConsistent
                            [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                            rt
                            (RCoRefl (TCon Zero))
                            ws
                            lr
                            (VTData (Is Zero) (Is []) (lookupAlgInd LHere))
                            (VTData (Is Zero) (Is []) (lookupAlgInd LHere))
                            (RCRefl (KCon LHere)) of
                            SHData _ _ Refl ->
                                case closedValueTyRepConsistent
                                    [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkNewDecl [] (TCon Zero)]
                                    rt
                                    (RCoRefl (TPrim PInt))
                                    ws
                                    lr
                                    VTPrim
                                    VTPrim
                                    (RCRefl KPrim) of
                                    SHPrim Refl -> True
        spineOk =
            case closedFunTypeHead
                (TCon (Succ Zero))
                (KCon (LThere LHere) :: HasKind BoxFamSig [] (TCon (Succ Zero)) (KFun (TTm (EMatch Matchable)) KType KType)) of
                CFSCon d ts Refl -> d == Succ Zero && ts == []
                CFSCast _ -> False
     in vtLamOk
            && vtLamRUnusedOk
            && vtLamRKeptOk
            && vtTLamOk
            && vtCoLamOk
            && vtCoLamROk
            && vtLitOk
            && vtConOk
            && vtMatchOk
            && vtPackOk
            && derivSize newtypeFnHasType > 0
            && castResultOk
            && joinRepOk
            && consistOk
            && spineOk

-- | Test C.90 nominal congruence lifting across the supported fragment.
testCongruence :: Bool
testCongruence =
    let kNat :: HasKind BoxFamSig [ECoer (TCon Zero) TMatchability] (TCon Zero) KType
        kNat = KCon LHere
        kMatch :: HasKind BoxFamSig [ECoer (TCon Zero) TMatchability] TMatchability KType
        kMatch = KMatchability
        dGam :: CoHas BoxFamSig [ECoer (TCon Zero) TMatchability] (CoVar Zero) (TCon Zero) TMatchability
        dGam = CVar EHere
        ltAll =
            LTAll
                (KTm TyMatch Refl)
                (fTyTTm (fEEMatch Unmatchable))
                WfKType
                fKKType
                (LTArr (KTm TyMatch Refl) (fTyTTm (fEEMatch Unmatchable)) (LTClosed fTyTMultMany KMultMany) LTVarHit (LTClosed (fTyVar Zero (NeqGt ltZeroSucc)) (KVarT EHere)))
        allOk =
            case liftCoZero
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]], MkFamilyDecl [KType] OpenEquations []]
                [ECoer (TCon Zero) TMatchability]
                KType
                (TCon Zero)
                TMatchability
                (CoVar Zero)
                (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero)) (TVar Zero)))
                kNat
                kMatch
                dGam
                ltAll of
                LiftedCo (Is eta) dco ->
                    eta == CoAll ModeP (TTm (EMatch Unmatchable)) KType (CoArr ModeP (TTm (EMatch Unmatchable)) (CoRefl TMultMany) (CoVar (Succ Zero)) (CoRefl (TVar Zero)))
                        && coSize dco > 0
        ltBoxCon = LTCon (Is (Succ Zero)) (Is [TVar Zero]) (Is KType) (KApp (KCon (LThere LHere)) (KVarT EHere) TRKType) fKKType (LTysCons LTVarHit LTysNil)
        conOk =
            case liftCoZero
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]], MkFamilyDecl [KType] OpenEquations []]
                [ECoer (TCon Zero) TMatchability]
                KType
                (TCon Zero)
                TMatchability
                (CoVar Zero)
                (TApp (TCon (Succ Zero)) (TVar Zero))
                kNat
                kMatch
                dGam
                ltBoxCon of
                LiftedCo (Is eta) dco ->
                    eta == CoCon (Succ Zero) [CoVar Zero] && coSize dco > 0
        ltBoxApp =
            LTApp
                (Is KType)
                (KApp (KCon (LThere LHere)) (KVarT EHere) TRKType)
                fKKType
                (LTClosed (fTyTCon (Succ Zero)) (KCon (LThere LHere)))
                LTVarHit
        appOk =
            case liftCoZero
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]], MkFamilyDecl [KType] OpenEquations []]
                [ECoer (TCon Zero) TMatchability]
                KType
                (TCon Zero)
                TMatchability
                (CoVar Zero)
                (TApp (TCon (Succ Zero)) (TVar Zero))
                kNat
                kMatch
                dGam
                ltBoxApp of
                LiftedCo (Is eta) dco ->
                    eta == CoApp (CoRefl (TCon (Succ Zero))) (CoVar Zero) && coSize dco > 0
        ltFam =
            LTFam
                (Is (Succ (Succ Zero)))
                (Is [TVar Zero])
                (LThere (LThere LHere))
                (KArgsCons (KVarT EHere) KArgsNil)
                (LTysCons LTVarHit LTysNil)
        famOk =
            case liftCoZero
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]], MkFamilyDecl [KType] OpenEquations []]
                [ECoer (TCon Zero) TMatchability]
                KType
                (TCon Zero)
                TMatchability
                (CoVar Zero)
                (TFam (Succ (Succ Zero)) [TVar Zero])
                kNat
                kMatch
                dGam
                ltFam of
                LiftedCo (Is eta) dco ->
                    eta == CoFamilyCong (Succ (Succ Zero)) [CoVar Zero] && coSize dco > 0
        ltEx =
            LTExists
                WfKType
                fKKType
                (KArr (KTm TyMatch Refl) KMultMany (KVarT (EThere EHere)) (KVarT EHere))
                (LTArr (KTm TyMatch Refl) (fTyTTm (fEEMatch Unmatchable)) (LTClosed fTyTMultMany KMultMany) LTVarHit (LTClosed (fTyVar Zero (NeqGt ltZeroSucc)) (KVarT EHere)))
        exOk =
            case liftCoZero
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]], MkFamilyDecl [KType] OpenEquations []]
                [ECoer (TCon Zero) TMatchability]
                KType
                (TCon Zero)
                TMatchability
                (CoVar Zero)
                (TExists ExplicitExists KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero)) (TVar Zero)))
                kNat
                kMatch
                dGam
                ltEx of
                LiftedCo (Is eta) dco ->
                    eta == CoExists ExplicitExists (CoAll ModeP (TTm (EMatch Unmatchable)) KType (CoArr ModeP (TTm (EMatch Unmatchable)) (CoRefl TMultMany) (CoVar (Succ Zero)) (CoRefl (TVar Zero))))
                        && coSize dco > 0
        ltPi =
            LTPi
                Refl
                KMultMany
                fTyTMultMany
                KMatchability
                fTyTMatchability
                (KArr (KTm TyMatch Refl) KMultMany (KVarT (EThere EHere)) KMatchability)
                (LTArr (KTm TyMatch Refl) (fTyTTm (fEEMatch Unmatchable)) (LTClosed fTyTMultMany KMultMany) LTVarHit (LTClosed fTyTMatchability KMatchability))
        piOk =
            case liftCoZero
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]], MkFamilyDecl [KType] OpenEquations []]
                [ECoer (TCon Zero) TMatchability]
                KType
                (TCon Zero)
                TMatchability
                (CoVar Zero)
                (TPi ModeP Specified TMultMany TMatchability (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero)) TMatchability))
                kNat
                kMatch
                dGam
                ltPi of
                LiftedCo (Is eta) dco ->
                    eta == CoPi ModeP Specified Specified TMultMany TMatchability (CoArr ModeP (TTm (EMatch Unmatchable)) (CoRefl TMultMany) (CoVar (Succ Zero)) (CoRefl TMatchability))
                        && coSize dco > 0
        ltPro = LTPro (Is Zero) (Is (Succ Zero)) (Is []) (Is [TVar Zero]) (Is (KTy (TCon Zero))) (KPro (lookupAlgInd LHere) KArgsNil (LThere LHere) (FieldsOfCons FieldsOfNil) (KFieldsCons (KVarR EHere) KFieldsNil)) (fKKTy (fTyTCon Zero)) fTysNil (LTysCons LTVarHit LTysNil)
        retOk =
            case liftCoZeroRet
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]], MkFamilyDecl [KType] OpenEquations []]
                []
                (TCon Zero)
                (ECon Zero Zero [] [] [] [] [])
                (ECon Zero Zero [] [] [] [] [])
                (CoRefl (reflect (ECon Zero Zero [] [] [] [] [])))
                (TPro Zero (Succ Zero) [] [TVar Zero])
                (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil)
                (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil)
                (CRefl (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil))
                ltPro of
                LiftedCo (Is eta) dco ->
                    eta == CoPro Zero (Succ Zero) [] [CoRefl (TPro Zero Zero [] [])] && coSize dco > 0
     in allOk && conOk && appOk && famOk && exOk && piOk && retOk

-- | Force a 'TeleCevOk' derivation tree.
teleCevSize :: TeleCevOk sig g vs ds -> Int
teleCevSize TCNil = 1
teleCevSize (TCSnocAll _ _ _ _ _ _ rest ht) = 1 + teleCevSize rest + kindSize ht
teleCevSize (TCSnocPi _ _ _ _ _ _ _ rest ht) = 1 + teleCevSize rest + kindSize ht
teleCevSize (TCSnocCo _ _ _ _ _ rest hc) = 1 + teleCevSize rest + coSize hc

-- | Force an 'ExprTeleVecOk' derivation tree.
exprTeleVecSize :: ExprTeleVecOk sig g args ds -> Int
exprTeleVecSize ETVNil = 1
exprTeleVecSize (ETVAll ht rest) = 1 + kindSize ht + exprTeleVecSize rest
exprTeleVecSize (ETVPi he rest) = 1 + derivSize he + exprTeleVecSize rest
exprTeleVecSize (ETVArr he rest) = 1 + derivSize he + exprTeleVecSize rest
exprTeleVecSize (ETVCo hc rest) = 1 + coSize hc + exprTeleVecSize rest
exprTeleVecSize (ETVRCo hr rest) = 1 + rcoSize hr + exprTeleVecSize rest

-- | Force an 'AppStepChain' derivation tree.
appStepChainSize :: AppStepChain sig g f args t0 r -> Int
appStepChainSize ASCNil = 1
appStepChainSize (ASCCons step rest) =
    let s = case step of
            StepTApp ht -> kindSize ht
            StepApp he -> derivSize he
            StepAppR he -> derivSize he
            StepCoApp hc -> coSize hc
            StepCoAppR hr -> rcoSize hr
     in 1 + s + appStepChainSize rest

-- | Force a 'WfKind' derivation tree.
wfKindSize :: WfKind sig g k -> Int
wfKindSize WfKType = 1
wfKindSize WfKPrimIndex = 1
wfKindSize (WfKTy hk) = 1 + kindSize hk
wfKindSize (WfKFun hm k1 k2 _) = 1 + kindSize hm + wfKindSize k1 + wfKindSize k2

-- | Force a 'VecSubstOk' derivation tree.
vecSubstSize :: VecSubstOk sig g items delta -> Int
vecSubstSize VSNil = 1
vecSubstSize (VSCons _ hit rest) =
    let h = case hit of
            HitType _ hk -> kindSize hk
            HitTerm _ hd -> derivSize hd
            HitRet _ hd -> derivSize hd
            HitCoer _ hc -> coSize hc
            HitRep _ hr -> rcoSize hr
            HitTypeR _ hk hd -> kindSize hk + derivSize hd
     in 1 + h + vecSubstSize rest

-- | Force Lemmas C.21–C.23, C.27, and C.28 on snoc-ordered 'TeleCevOk' and lengths.
testCevAndLengths :: Bool
testCevAndLengths =
    let vec3 =
            TVAll
                KMatchability
                ( TVPi
                    (KTm TyMatch Refl)
                    (TVCoer (CRefl KMatchability) TVNil)
                )
        lenVecOk =
            case teleVecLen
                []
                []
                [TVTy TMatchability, TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                vec3 of
                Refl -> True
        cev3 =
            teleVecToCev
                []
                []
                [TVTy TMatchability, TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                vec3
        lenCevOk =
            case teleCevLen
                []
                []
                [TVTy TMatchability, TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                cev3 of
                Refl -> teleCevSize cev3 > 3
        roundTrip =
            teleCevToVec
                []
                []
                [TVTy TMatchability, TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                cev3
        roundTripOk = teleVecSize roundTrip > 3
        directCev =
            teleCevConsAll
                []
                []
                ModeP
                (TTm (EMatch Unmatchable))
                KType
                TMatchability
                [TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
                [TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                KMatchability
                ( teleCevConsPi
                    []
                    []
                    ModeP
                    Specified
                    TMultMany
                    TMatchability
                    (TTm (EMatch Matchable))
                    [TVCo (CoRefl TMatchability)]
                    [TeleCo TMatchability TMatchability]
                    (KTm TyMatch Refl)
                    ( teleCevConsCo
                        []
                        []
                        TMatchability
                        TMatchability
                        (CoRefl TMatchability)
                        []
                        []
                        (CRefl KMatchability)
                        TCNil
                    )
                )
        directOk = teleCevSize directCev > 3
        coVec =
            TCVAll
                (CRefl KMatchability)
                KMatchability
                KMatchability
                ( TCVPi
                    (CRefl (KTm TyMatch Refl))
                    (KTm TyMatch Refl)
                    (KTm TyMatch Refl)
                    (TCVCoer (CRefl KMatchability) (CRefl KMatchability) TCVNil)
                )
        coLenOk =
            case teleCoVecLenL
                []
                []
                [TCInst (CoRefl TMatchability), TCInstR (CoRefl (TTm (EMatch Matchable))), TCCoInst (CoRefl TMatchability) (CoRefl TMatchability)]
                [TVTy TMatchability, TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                [TVTy TMatchability, TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                coVec of
                Refl ->
                    case teleCoVecLenR
                        []
                        []
                        [TCInst (CoRefl TMatchability), TCInstR (CoRefl (TTm (EMatch Matchable))), TCCoInst (CoRefl TMatchability) (CoRefl TMatchability)]
                        [TVTy TMatchability, TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
                        [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                        [TVTy TMatchability, TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
                        [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
                        coVec of
                        Refl -> True
     in lenVecOk && lenCevOk && roundTripOk && directOk && coLenOk

-- | Force Lemmas C.30, C.31, and the C.30 counterexample across all five application rules.
testAppSpine :: Bool
testAppSpine =
    let headDeriv = TyVar EHere
        vec5 =
            ETVAll
                KMatchability
                ( ETVPi
                    TyMatch
                    ( ETVArr
                        TyMatch
                        ( ETVCo
                            (CRefl KMatchability)
                            (ETVRCo (RCRefl KMatchability) ETVNil)
                        )
                    )
                )
        lenOk =
            case exprTeleVecLen
                []
                [ ETerm
                    ( exprTeleTy
                        [ ETeleAll ModeP (TTm (EMatch Unmatchable)) KType
                        , ETelePi ModeP Specified TMultMany (TVar Zero)
                        , ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero))
                        , ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero))
                        , ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))
                        ]
                        (TVar (Succ (Succ (Succ Zero))))
                    )
                ]
                [ EATy TMatchability
                , EATM (EMatch Matchable)
                , EATM (EMatch Unmatchable)
                , EACo (CoRefl TMatchability)
                , EARCo (RCoRefl TMatchability)
                ]
                [ ETeleAll ModeP (TTm (EMatch Unmatchable)) KType
                , ETelePi ModeP Specified TMultMany (TVar Zero)
                , ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero))
                , ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero))
                , ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))
                ]
                vec5 of
                Refl -> True
        appDeriv =
            exprTeleApp
                []
                [ ETerm
                    ( exprTeleTy
                        [ ETeleAll ModeP (TTm (EMatch Unmatchable)) KType
                        , ETelePi ModeP Specified TMultMany (TVar Zero)
                        , ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero))
                        , ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero))
                        , ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))
                        ]
                        (TVar (Succ (Succ (Succ Zero))))
                    )
                ]
                (EVar Zero)
                [ ETeleAll ModeP (TTm (EMatch Unmatchable)) KType
                , ETelePi ModeP Specified TMultMany (TVar Zero)
                , ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero))
                , ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero))
                , ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))
                ]
                (TVar (Succ (Succ (Succ Zero))))
                [ EATy TMatchability
                , EATM (EMatch Matchable)
                , EATM (EMatch Unmatchable)
                , EACo (CoRefl TMatchability)
                , EARCo (RCoRefl TMatchability)
                ]
                headDeriv
                vec5
        appOk = derivSize appDeriv > 5
        stepsOk =
            case appSpineInvertSteps
                []
                [ ETerm
                    ( exprTeleTy
                        [ ETeleAll ModeP (TTm (EMatch Unmatchable)) KType
                        , ETelePi ModeP Specified TMultMany (TVar Zero)
                        , ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero))
                        , ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero))
                        , ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))
                        ]
                        (TVar (Succ (Succ (Succ Zero))))
                    )
                ]
                (EVar Zero)
                [EATy TMatchability, EATM (EMatch Matchable)]
                [EATM (EMatch Unmatchable), EACo (CoRefl TMatchability), EARCo (RCoRefl TMatchability)]
                appDeriv of
                MkAppSpineStepsInv hf chain ->
                    derivSize hf > 0
                        && appStepChainSize chain > 3
                        && derivSize (appSpineChainApply hf chain) > 5
        prefixOk =
            case appSpinePrefixType
                []
                [ ETerm
                    ( exprTeleTy
                        [ ETeleAll ModeP (TTm (EMatch Unmatchable)) KType
                        , ETelePi ModeP Specified TMultMany (TVar Zero)
                        , ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero))
                        , ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero))
                        , ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))
                        ]
                        (TVar (Succ (Succ (Succ Zero))))
                    )
                ]
                (EVar Zero)
                [EATy TMatchability]
                [EATM (EMatch Matchable), EATM (EMatch Unmatchable), EACo (CoRefl TMatchability), EARCo (RCoRefl TMatchability)]
                appDeriv of
                MkHasPrefixType hp -> derivSize hp > 0
        knownOk =
            case appSpineInvertKnown
                []
                [ ETerm
                    ( exprTeleTy
                        [ ETeleAll ModeP (TTm (EMatch Unmatchable)) KType
                        , ETelePi ModeP Specified TMultMany (TVar Zero)
                        , ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero))
                        , ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero))
                        , ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))
                        ]
                        (TVar (Succ (Succ (Succ Zero))))
                    )
                ]
                (EVar Zero)
                []
                [ EATy TMatchability
                , EATM (EMatch Matchable)
                , EATM (EMatch Unmatchable)
                , EACo (CoRefl TMatchability)
                , EARCo (RCoRefl TMatchability)
                ]
                [ ETeleAll ModeP (TTm (EMatch Unmatchable)) KType
                , ETelePi ModeP Specified TMultMany (TVar Zero)
                , ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero))
                , ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero))
                , ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))
                ]
                (TVar (Succ (Succ (Succ Zero))))
                appDeriv
                headDeriv
                Refl of
                MkAppSpineKnownInv okVec Refl -> exprTeleVecSize okVec > 5
        c30Ok =
            wfCtxSize c30CtxWf == 2
                && derivSize c30HeadTyped == 2
                && derivSize c30AppTyped > 2
                && case appSpineInvertSteps [] c30Ctx c30Head [] c30Args c30AppTyped of
                    MkAppSpineStepsInv hf chain -> derivSize hf == 2 && appStepChainSize chain > 2
     in lenOk && appOk && stepsOk && prefixOk && knownOk && c30Ok

-- | Force Lemma C.37 across all seven judgments with a non-empty suffix context @loc@ and bridges.
testVecSubst :: Bool
testVecSubst =
    let vs2 =
            VSCons
                (Is (EType KType))
                (HitType (Is TMatchability) KMatchability)
                ( VSCons
                    (Is (ECoer TMatchability TMatchability))
                    (HitCoer (Is (CoRefl TMatchability)) (CRefl KMatchability))
                    VSNil
                )
        lenOk =
            case vecSubstLen
                []
                []
                [ MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect TMatchability)
                , MkSubItem (RANom (CoRefl TMatchability)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                ]
                [EType KType, ECoer (TVar Zero) (TVar Zero)]
                vs2 of
                Refl -> vecSubstSize vs2 > 2
        wkRes =
            vecSubstWfKind
                []
                []
                [ETerm (TVar (Succ Zero))]
                [ MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect TMatchability)
                , MkSubItem (RANom (CoRefl TMatchability)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                ]
                [EType KType, ECoer (TVar Zero) (TVar Zero)]
                (KTy (TVar (Succ (Succ Zero))))
                vs2
                (WfKTy (KVarT (EThere (EThere EHere))))
        hkRes =
            vecSubstKindThm
                []
                []
                [ETerm (TVar (Succ Zero))]
                [ MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect TMatchability)
                , MkSubItem (RANom (CoRefl TMatchability)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                ]
                [EType KType, ECoer (TVar Zero) (TVar Zero)]
                (TVar (Succ (Succ Zero)))
                vs2
                (KVarT (EThere (EThere EHere)))
        htRes =
            vecSubstType
                []
                []
                [ETerm (TVar (Succ Zero))]
                [ MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect TMatchability)
                , MkSubItem (RANom (CoRefl TMatchability)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                ]
                [EType KType, ECoer (TVar Zero) (TVar Zero)]
                (ECast (EVar Zero) (CoVar (Succ Zero)))
                vs2
                (TyCast (TyVar EHere) (CVar (EThere EHere)) (KVarT (EThere (EThere EHere))))
        hcRes =
            vecSubstCoThm
                []
                []
                [ETerm (TVar (Succ Zero))]
                [ MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect TMatchability)
                , MkSubItem (RANom (CoRefl TMatchability)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                ]
                [EType KType, ECoer (TVar Zero) (TVar Zero)]
                (CoVar (Succ Zero))
                vs2
                (CVar (EThere EHere))
        hrRes =
            vecSubstRCoThm
                []
                []
                [ETerm (TVar (Succ Zero))]
                [ MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect TMatchability)
                , MkSubItem (RANom (CoRefl TMatchability)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                ]
                [EType KType, ECoer (TVar Zero) (TVar Zero)]
                (RCoSub (CoVar (Succ Zero)))
                vs2
                (RCSub (CVar (EThere EHere)))
        wgIn =
            ExtendCtx
                (TermEntry (LiftedResult (KVarT (EThere EHere))))
                ( ExtendCtx
                    (NomEntry (KVarT EHere) (KVarT EHere))
                    (ExtendCtx (TypeEntry WfKType) EmptyCtx)
                )
        wgRes =
            vecSubstWfCtx
                []
                []
                [ETerm (TVar (Succ Zero))]
                [ MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect TMatchability)
                , MkSubItem (RANom (CoRefl TMatchability)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                ]
                [EType KType, ECoer (TVar Zero) (TVar Zero)]
                vs2
                wgIn
        stRes =
            vecSubstStep
                []
                []
                [ETerm (TVar (Succ Zero))]
                [ MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect TMatchability)
                , MkSubItem (RANom (CoRefl TMatchability)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                ]
                [EType KType, ECoer (TVar Zero) (TVar Zero)]
                (EApp (ELam ModeP TMultMany (TVar (Succ Zero)) (EVar Zero)) (EVar Zero))
                vs2
                SBeta
        stepOk = case stRes of
            SBeta -> True
        teleBridge =
            teleVecToSubst
                []
                []
                [TVTy TMatchability, TVCo (CoRefl TMatchability)]
                [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TeleCo (TVar Zero) (TVar Zero)]
                (TVAll KMatchability (TVCoer (CRefl KMatchability) TVNil))
        exprBridge =
            exprTeleVecToSubst
                []
                []
                [EATy TMatchability, EATM (EMatch Matchable), EATM (EMatch Unmatchable), EACo (CoRefl TMatchability), EARCo (RCoRefl TMatchability)]
                [ ETeleAll ModeP (TTm (EMatch Unmatchable)) KType
                , ETelePi ModeP Specified TMultMany (TVar Zero)
                , ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero))
                , ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero))
                , ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))
                ]
                (ETVAll KMatchability (ETVPi TyMatch (ETVArr TyMatch (ETVCo (CRefl KMatchability) (ETVRCo (RCRefl KMatchability) ETVNil)))))
        ht0 =
            vecSubstType0
                []
                []
                (exprTeleArgsToSubItems [ETeleAll ModeP (TTm (EMatch Unmatchable)) KType, ETelePi ModeP Specified TMultMany (TVar Zero), ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero)), ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero)), ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))] [EATy TMatchability, EATM (EMatch Matchable), EATM (EMatch Unmatchable), EACo (CoRefl TMatchability), EARCo (RCoRefl TMatchability)])
                (exprTeleToCtxEntries [ETeleAll ModeP (TTm (EMatch Unmatchable)) KType, ETelePi ModeP Specified TMultMany (TVar Zero), ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero)), ETeleCo (TVar (Succ Zero)) (TVar (Succ Zero)), ETeleRCo (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero)))])
                (EVar (Succ (Succ Zero)))
                exprBridge
                (TyVarR (EThere (EThere EHere)))
     in lenOk
            && wfKindSize wkRes > 0
            && kindSize hkRes > 0
            && derivSize htRes > 0
            && coSize hcRes > 0
            && rcoSize hrRes > 0
            && wfCtxSize wgRes == 2
            && stepOk
            && vecSubstSize teleBridge > 2
            && vecSubstSize exprBridge > 4
            && derivSize ht0 > 0

-- | Check evaluation, erasure reflection and quantitative typing of a lifted Solo field.
soloResultTests :: List (Tuple2 String Bool)
soloResultTests =
    [ ("Solo value leaves a suspended bottom field untouched", isNothing (stepOf sig NoRoles (ESolo (EFix bit (EVar Zero)))))
    , ("Solo field must be lifted", isNothing (checkClosed sig (ESolo (ELit (LWord BZero)))) && isNothing (checkClosed sig (ESolo (ESolo yes))))
    , ("open Solo projection preserves the free field through nominal and representational casts", openProjection)
    , ("Solo case accepts an exact-use One selector", usage (body TMultOne select) == Just True)
    , ("Solo case rejects an ordinary-typed zero-use One selector", usage (body TMultMany (discard TMultOne)) == Just False)
    , ("Solo case accepts an ignoring Many selector on an unrestricted payload", usage (body TMultMany (discard TMultMany)) == Just True)
    , ("Solo case rejects an ignoring Many selector on a free linear payload", usage (body TMultOne (discard TMultMany)) == Just False)
    ]
  where
    sig = [MkDecl [] [MkCon []]]
    bit = TCon Zero
    yes = ECon Zero Zero [] [] [] [] []
    select = ELam ModeP TMultOne bit (EVar Zero)
    discard mp = ELam ModeP mp bit yes
    body mp arm = ELam ModeP mp bit (ECaseSolo (ESolo (EVar Zero)) arm)
    openCase = ECaseSolo (ECastR (ECast (ESolo (EVar Zero)) (CoRefl (TSolo bit))) (RCoRefl (TSolo bit))) select
    openProjection = case checkClosed sig (ELam ModeP TMultMany bit openCase) of
        Just (Checked ws _ (TyLam _ _ de _)) -> case inspect eraseTerm openCase of
            Reveal (RApp (RLam _) _) Refl ->
                case reflectOpenStep sig [ETerm bit] ws (NCTerm NCNil) openCase de RSBeta of
                    ReflectOpen (Is (EApp _ (ECastR (EVar Zero) (RCoSoloField _)))) _ _ Refl -> True
                    _ -> False
            _ -> False
        Nothing -> False
    usage :: foreach (term :: Expr) -> Maybe Bool
    usage term = case checkClosed sig term of
        Just (Checked _ _ d) -> Just (isJust (checkTypedUsageClosed sig term d))
        Nothing -> Nothing

-- | All Appendix C metatheory tests.
appendixCTests :: List (Tuple2 String Bool)
appendixCTests =
    [ ("Appendix C.83 untyped counterexample steps while rejected and erasures diverge", testC83)
    , ("Appendix C.5/C.6(6)/C.10(6)/C.35(6)/C.36(6) context lemmas force cleanly", testContextLemmas)
    , ("Appendix C.7/C.8 subcontext-returning variable and coercion lookup lemmas", testSubcontextLookup)
    , ("Appendix C.52 two-sided nominal and representational ParStar/Join substitution", testParExt)
    , ("Appendix C.11 unconditional structural strengthening across all judgments", testStrengthen)
    , ("Appendix C.12 erased/signature scoping", testScoping)
    , ("Appendix C.20(1-2) unconditional syntactic determinacy of kind/ty/co/rco", testDeterminacy)
    , ("Appendix C.21-C.23/C.27/C.28 snoc-ordered Cev vectors, Vec/Cev equivalence, and lengths", testCevAndLengths)
    , ("Appendix C.24-C.26/C.32/C.39 identity telescopes, vector snoc, and telescope instantiation", testTelescopes)
    , ("Appendix C.30/C.31 mixed expression spines, telescope application, inversion, and C.30 counterexample", testAppSpine)
    , ("Appendix C.37 iterated vector substitution across all seven judgments and bridges", testVecSubst)
    , ("Appendix C.75/C.78/C.86 canonical forms, open progress, and open reflection in IrrelOnly", testOpenEval)
    , ("Appendix C.76 bare value types, cast-value classification, and head consistency", testValueTypes)
    , ("Appendix C.90 nominal congruence lifting across the supported fragment", testCongruence)
    ]
        ++ soloResultTests
