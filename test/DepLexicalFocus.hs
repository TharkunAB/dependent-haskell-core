{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Tests for exhaustive lexical focus, cast-headed consumers, strict
constructor fields preceded by silent casts, retained matches, nonlinear
siblings, and arbitrary-depth multi-frame silent release.
-}
module DepLexicalFocus (lexicalFocusTests) where

import DHCore.Dep.Check (wfSig)
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Fresh (fEEMatch, fKKTy, fKKType, fTyTArr, fTyTCon, fTyTExists, fTyTMatchability, fTyTPrim, fTyTTm)
import DHCore.Dep.Prim (Binary (..))
import DHCore.Dep.ScopedSelector.Closing (closeFrames (..))
import DHCore.Dep.ScopedSelector.Descent (State (..))
import DHCore.Dep.ScopedSelector.Focus (Context (..), FieldPath (..))
import DHCore.Dep.ScopedSelector.Nesting (Frames (..), Nested (..))
import DHCore.Dep.ScopedSelector.Scope (Scope (..))
import DHCore.Dep.ScopedSelector.Transition (
    ActiveFocus (..),
    CursorTransition (..),
    DrainedNested (..),
    MachineProgress (..),
    MachineState (..),
    MachineTransition (..),
    QuietTrace (..),
    SingleTransition (..),
    drainOutermost,
    progressMachine,
    quietTraceUnchanged,
    reflectNestedStep,
    stepFocusCursor,
    stepSingleFrame,
 )
import DHCore.Dep.Sig (FieldsOf (..), Is (..), Lookup (..))
import DHCore.Dep.StrictFields (FieldStep (..), FieldsReady (..))
import DHCore.Dep.Syntax hiding (RCoApp)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3)

type N0 = Zero
type N1 = Succ N0
type N2 = Succ N1

-- | Count the number of silent transitions in a 'QuietTrace'.
traceLen :: QuietTrace sig g r s t -> Nat
traceLen QTRefl = Zero
traceLen (QTStep _ _ rest) = Succ (traceLen rest)

-- | Signature with one datatype containing two strict primitive Word# fields.
type SigWordPair = [MkDecl [] [MkCon [SPrimField PWord, SPrimField PWord]]]

-- | Signature with a two-constructor nullary datatype for retained matches.
type SigBit = [MkDecl [] [MkCon [], MkCon []]]

-- 1. Cast-headed consumer (ECast + ECastR) with an unevaluated nonlinear sibling copy.

type SchemaM = TExists ExplicitExists KType TMatchability
type ProdM = ELet TMatchability (EMatch Matchable) (EPack SchemaM TMatchability (EVar N0))
type BodyM = ECaseMatch (ECast (ECastR (EVar N0) (RCoRefl TMatchability)) (CoRefl TMatchability)) TMatchability (EVar N0) (EMatch Unmatchable)

prodM :: Expr
prodM = ELet TMatchability (EMatch Matchable) (EPack (TExists ExplicitExists KType TMatchability) TMatchability (EVar Zero))

scopeM :: Scope [] [] ProdM BodyM TMatchability
scopeM =
    Scope
        (Is KType)
        (Is TMatchability)
        ( TyLet
            KMatchability
            TyMatch
            (TyPack (KExists WfKType KMatchability) KMatchability (TyVar EHere))
            (fTyTExists ExplicitExists fKKType fTyTMatchability)
        )
        ( TyCaseMatch
            (TyCast (TyCastR (TyVar EHere) RCRefl KMatchability) CRefl KMatchability)
            (LiftedResult KMatchability)
            (TyVar EHere)
            TyMatch
        )

-- | Cast-headed consumer (ECast + ECastR) preserves an unevaluated nonlinear sibling copy.
testCastHeadNonlinear :: Bool
testCastHeadNonlinear = case wfSig [] of
    Nothing -> False
    Just ws ->
        case stepSingleFrame
            []
            (ELet TMatchability (EMatch Matchable) (EPack (TExists ExplicitExists KType TMatchability) TMatchability (EVar Zero)))
            (ECaseMatch (ECast (ECastR (EVar Zero) (RCoRefl TMatchability)) (CoRefl TMatchability)) TMatchability (EVar Zero) (EMatch Unmatchable))
            TMatchability
            ws
            scopeM
            (RSCaseScrut RSLet) of
            SingleFocused (Is f) (Is k) (Is a) (Is q) (Is cur) _ cursor _ Refl Refl ->
                case q of
                    Match (Cast (CastR Hole _) _) _ _ _ ->
                        case stepFocusCursor
                            []
                            f
                            k
                            a
                            TMatchability
                            (ELet TMatchability (EMatch Matchable) (EPack (TExists ExplicitExists KType TMatchability) TMatchability (EVar Zero)))
                            cur
                            q
                            ws
                            cursor
                            (RSCase ReadyEnd LHere) of
                            CursorReleased _ (Is _) (Is eNext) _ _ dOpen dNext _ _ _ _ ->
                                derivSize dOpen > 0
                                    && derivSize dNext > 0
                                    && eraseTerm eNext == eraseTerm prodM
                            _ -> False
                    _ -> False
            _ -> False

-- 2. Strict constructor field preceded by a silent cast on a primitive literal.

type WTy = TPrim PWord
type ThunkW = TArr (TTm (EMatch Unmatchable)) TMatchability WTy
type SchemaW = TExists ExplicitExists KType ThunkW
type Lit0 = ELit (LWord BZero)
type LamLit0 = ELam TMatchability Lit0
type ProdW = ELet ThunkW LamLit0 (EPack SchemaW TMatchability (EVar N0))
type ArmW = ELam ThunkW (ELam ThunkW (EMatch Matchable))
type ConW = ECon N0 N0 [] [TagPrim, TagPrim] [] [] [ECastR Lit0 (RCoRefl WTy), EApp (EVar N0) (EMatch Matchable)]
type BodyW = ECase ConW TMatchability [ArmW]

kThunkW :: HasKind SigWordPair g ThunkW KType
kThunkW = KArrPrim (KTm TyMatch Refl) KMatchability

scopeW :: Scope SigWordPair [] ProdW BodyW TMatchability
scopeW =
    Scope
        (Is KType)
        (Is (TArr (TTm (EMatch Unmatchable)) TMatchability (TPrim PWord)))
        ( TyLet
            kThunkW
            (TyLam KMatchability (TyLit :: HasType SigWordPair [ETerm TMatchability] Lit0 WTy) (fTyTPrim PWord))
            (TyPack (KExists WfKType kThunkW) KMatchability (TyVar EHere))
            (fTyTExists ExplicitExists fKKType (fTyTArr (fTyTTm (fEEMatch Unmatchable)) fTyTMatchability (fTyTPrim PWord)))
        )
        ( TyCase
            ( TyCon
                LHere
                LHere
                KArgsNil
                ( SlotsPrim
                    (TyCastRPrim (TyLit :: HasType SigWordPair [ETerm ThunkW, EType KType] Lit0 WTy) RCRefl)
                    (SlotsPrim (TyApp (TyVar EHere) TyMatch) SlotsNil)
                )
            )
            LHere
            KArgsNil
            (LiftedResult KMatchability)
            ( AltsCons
                ( TyLam
                    kThunkW
                    (TyLam kThunkW (TyMatch :: HasType SigWordPair [ETerm ThunkW, ETerm ThunkW, ETerm ThunkW, EType KType] (EMatch Matchable) TMatchability) fTyTMatchability)
                    (fTyTArr (fTyTTm (fEEMatch Unmatchable)) (fTyTArr (fTyTTm (fEEMatch Unmatchable)) fTyTMatchability (fTyTPrim PWord)) fTyTMatchability)
                )
                AltsNil
            )
        )

-- | Strict constructor field preceded by a silent cast on a primitive literal.
testStrictFieldCast :: Bool
testStrictFieldCast = case wfSig [MkDecl [] [MkCon [SPrimField PWord, SPrimField PWord]]] of
    Nothing -> False
    Just ws ->
        case stepSingleFrame
            [MkDecl [] [MkCon [SPrimField PWord, SPrimField PWord]]]
            (ELet (TArr (TTm (EMatch Unmatchable)) TMatchability (TPrim PWord)) (ELam TMatchability (ELit (LWord BZero))) (EPack (TExists ExplicitExists KType (TArr (TTm (EMatch Unmatchable)) TMatchability (TPrim PWord))) TMatchability (EVar Zero)))
            ( ECase
                (ECon Zero Zero [] [TagPrim, TagPrim] [] [] [ECastR (ELit (LWord BZero)) (RCoRefl (TPrim PWord)), EApp (EVar Zero) (EMatch Matchable)])
                TMatchability
                [ELam (TArr (TTm (EMatch Unmatchable)) TMatchability (TPrim PWord)) (ELam (TArr (TTm (EMatch Unmatchable)) TMatchability (TPrim PWord)) (EMatch Matchable))]
            )
            TMatchability
            ws
            scopeW
            (RSCaseScrut (RSConField (FieldPastPrim (FieldHere (RSAppL RSLet))))) of
            SingleFocused (Is f) (Is k) (Is a) (Is q) (Is cur) _ cursor _ eqFill eqOut ->
                case q of
                    Case (ConField _ _ _ _ _ _ (FAfterPrim _ (FHere _)) (Fun Hole _)) _ _ ->
                        case eqFill of
                            Refl -> case eqOut of
                                Refl ->
                                    case stepFocusCursor
                                        [MkDecl [] [MkCon [SPrimField PWord, SPrimField PWord]]]
                                        f
                                        k
                                        a
                                        TMatchability
                                        (ELet (TArr (TTm (EMatch Unmatchable)) TMatchability (TPrim PWord)) (ELam TMatchability (ELit (LWord BZero))) (EPack (TExists ExplicitExists KType (TArr (TTm (EMatch Unmatchable)) TMatchability (TPrim PWord))) TMatchability (EVar Zero)))
                                        cur
                                        q
                                        ws
                                        cursor
                                        (RSCaseScrut (RSConField (FieldPastPrim (FieldHere RSBeta)))) of
                                        CursorReleased _ (Is _) (Is eNext) _ _ dOpen dNext _ _ _ _ ->
                                            derivSize dOpen > 0
                                                && derivSize dNext > 0
                                                && eraseTerm eNext
                                                    == eraseTerm
                                                        ( ECase
                                                            (ECon Zero Zero [] [TagPrim, TagPrim] [] [] [ELit (LWord BZero), ELit (LWord BZero)])
                                                            TMatchability
                                                            [ELam (TArr (TTm (EMatch Unmatchable)) TMatchability (TPrim PWord)) (ELam (TArr (TTm (EMatch Unmatchable)) TMatchability (TPrim PWord)) (EMatch Matchable))]
                                                        )
                                        _ -> False
                    _ -> False
            _ -> False

-- 3. Retained match (ECaseR) scrutinizing a cast-wrapped demanded package.

type BitTy = TCon N0
type SchemaB = TExists ExplicitExists KType BitTy
type B0 = ECon N0 N0 [] [] [] [] []
type ProdB = ELet BitTy B0 (EPack SchemaB TMatchability (EVar N0))
type ScrutB = ECast (EVar N0) (CoRefl BitTy)
type IxB = TTm ScrutB
type BodyB = ECaseR IxB ScrutB (CoRefl IxB) TMatchability [ECoLam IxB (TPro N0 N0 [] []) (EMatch Matchable), ECoLam IxB (TPro N0 N1 [] []) (EMatch Unmatchable)]

scopeB :: Scope SigBit [] ProdB BodyB TMatchability
scopeB =
    let kBit = KCon LHere
        dScrut = TyCast (TyVar EHere) CRefl kBit
     in Scope
            (Is KType)
            (Is (TCon Zero))
            ( TyLet
                kBit
                (TyCon LHere LHere KArgsNil SlotsNil)
                (TyPack (KExists WfKType kBit) KMatchability (TyVar EHere))
                (fTyTExists ExplicitExists fKKType (fTyTCon Zero))
            )
            ( TyCaseR
                dScrut
                (KTm dScrut Refl)
                CRefl
                LHere
                KArgsNil
                KMatchability
                ( AltsRCons
                    FieldsOfNil
                    (TyCoLam (KTm dScrut Refl) (KPro LHere KArgsNil LHere FieldsOfNil KFieldsNil) KMatchability TyMatch)
                    (AltsRCons FieldsOfNil (TyCoLam (KTm dScrut Refl) (KPro LHere KArgsNil (LThere LHere) FieldsOfNil KFieldsNil) KMatchability TyMatch) AltsRNil)
                )
            )

-- | Retained match (ECaseR) reflects a focused cast-wrapped package via CoStep.
testRetainedCaseFocus :: Bool
testRetainedCaseFocus = case wfSig [MkDecl [] [MkCon [], MkCon []]] of
    Nothing -> False
    Just ws ->
        case stepSingleFrame
            [MkDecl [] [MkCon [], MkCon []]]
            (ELet (TCon Zero) (ECon Zero Zero [] [] [] [] []) (EPack (TExists ExplicitExists KType (TCon Zero)) TMatchability (EVar Zero)))
            ( ECaseR
                (TTm (ECast (EVar Zero) (CoRefl (TCon Zero))))
                (ECast (EVar Zero) (CoRefl (TCon Zero)))
                (CoRefl (TTm (ECast (EVar Zero) (CoRefl (TCon Zero)))))
                TMatchability
                [ ECoLam (TTm (ECast (EVar Zero) (CoRefl (TCon Zero)))) (TPro Zero Zero [] []) (EMatch Matchable)
                , ECoLam (TTm (ECast (EVar Zero) (CoRefl (TCon Zero)))) (TPro Zero (Succ Zero) [] []) (EMatch Unmatchable)
                ]
            )
            TMatchability
            ws
            scopeB
            (RSCaseRScrut RSLet) of
            SingleFocused (Is f) (Is k) (Is a) (Is q) (Is cur) _ cursor _ eqFill eqOut ->
                case q of
                    CaseR _ (Cast Hole _) _ _ _ ->
                        case eqFill of
                            Refl -> case eqOut of
                                Refl ->
                                    case stepFocusCursor
                                        [MkDecl [] [MkCon [], MkCon []]]
                                        f
                                        k
                                        a
                                        TMatchability
                                        (ELet (TCon Zero) (ECon Zero Zero [] [] [] [] []) (EPack (TExists ExplicitExists KType (TCon Zero)) TMatchability (EVar Zero)))
                                        cur
                                        q
                                        ws
                                        cursor
                                        (RSCaseR ReadyEnd LHere) of
                                        CursorReleased _ (Is _) (Is eNext) _ _ dOpen dNext _ _ _ _ ->
                                            derivSize dOpen > 0
                                                && derivSize dNext > 0
                                                && eraseTerm eNext == RCoApp (RCoLam (eraseTerm (EMatch Matchable)))
                                                && rStepOf (eraseTerm eNext) == Just (eraseTerm (EMatch Matchable))
                                        _ -> False
                    _ -> False
            _ -> False

-- 4. Already-valued single frame releases silently via Quiet and reflects step.

type ValProdM = EPack SchemaM TMatchability (EMatch Matchable)
type ValBodyM = ECaseMatch (EVar N0) TMatchability (EMatch Unmatchable) (EMatch Matchable)

scopeValM :: Scope [] [] ValProdM ValBodyM TMatchability
scopeValM =
    Scope
        (Is KType)
        (Is TMatchability)
        (TyPack (KExists WfKType KMatchability) KMatchability TyMatch)
        (TyCaseMatch (TyVar EHere) (LiftedResult KMatchability) TyMatch TyMatch)

-- | Already-valued single frame releases silently via Quiet and reflects the step.
testValuedSingleRelease :: Bool
testValuedSingleRelease = case wfSig [] of
    Nothing -> False
    Just ws ->
        case stepSingleFrame
            []
            (EPack (TExists ExplicitExists KType TMatchability) TMatchability (EMatch Matchable))
            (ECaseMatch (EVar Zero) TMatchability (EMatch Unmatchable) (EMatch Matchable))
            TMatchability
            ws
            scopeValM
            (RSCase ReadyEnd LHere) of
            SingleReleased _ _ _ (Is _) (Is eNext) _ _ dOpen _ dNext _ ->
                derivSize dOpen > 0
                    && derivSize dNext > 0
                    && eraseTerm eNext == eraseTerm (EMatch Unmatchable)
            _ -> False

-- 5. Nested two-frame release pops an outer package beneath a dependent inner frame via Descent.accessible.

type SchemaMK = TExists ExplicitExists (KTy TMatchability) TMatchability
type OuterM = EPack SchemaMK (TTm (EMatch Matchable)) (EMatch Matchable)
type InnerM = EPack SchemaMK (TVar N1) (EVar N0)
type NestedBody = ECaseMatch (EVar N2) TMatchability (EVar N0) (EMatch Unmatchable)

nestedOuterDemand :: Nested [] [] TMatchability [InnerM, OuterM] NestedBody
nestedOuterDemand =
    let kSchema = KExists (WfKTy KMatchability) KMatchability
        dOuter = TyPack kSchema (KTm (TyMatch :: HasType [] [] (EMatch Matchable) TMatchability) Refl) TyMatch
        dInner = TyPack kSchema (KVarT (EThere EHere)) (TyVar EHere)
        frames = Push dInner (Push dOuter Base)
        de = TyCaseMatch (TyVar (EThere (EThere EHere))) (LiftedResult KMatchability) (TyVar EHere) TyMatch
     in Nested frames de

-- | Two nested frames where inner depends on outer pop the outer package from depth 2 -> 1 preserving closeFrames.
testNestedDepthRelease :: Bool
testNestedDepthRelease = case wfSig [] of
    Nothing -> False
    Just ws ->
        let outerE = EPack (TExists ExplicitExists (KTy TMatchability) TMatchability) (TTm (EMatch Matchable)) (EMatch Matchable)
            innerE = EPack (TExists ExplicitExists (KTy TMatchability) TMatchability) (TVar (Succ Zero)) (EVar Zero)
            bodyE = ECaseMatch (EVar (Succ (Succ Zero))) TMatchability (EVar Zero) (EMatch Unmatchable)
         in case drainOutermost [] TMatchability [innerE, outerE] bodyE ws nestedOuterDemand (RSCase ReadyEnd LHere) of
                DrainedBody (Is ps1) (Is e1) tr (Nested frames1 de1) _ _ ->
                    case quietTraceUnchanged (At [innerE, outerE] bodyE) (At ps1 e1) tr of
                        Refl -> case ps1 of
                            [innerClosed] -> case frames1 of
                                Push dInnerClosed Base ->
                                    traceLen tr == Succ Zero
                                        && derivSize dInnerClosed > 0
                                        && derivSize de1 > 0
                                        && eraseTerm innerClosed == eraseTerm (EMatch Matchable)
                            _ -> False
                _ -> False

-- 6. General open BodyStep (ELet + ECast beyond Principal) under a diverging KTy frame.

type DivProdMK = EFix SchemaMK (EVar N0)
type OpenBodyMK = ELet TMatchability (ECast (EMatch Matchable) (CoRefl TMatchability)) (EVar N0)

nestedOpenBody :: Nested [] [] TMatchability [DivProdMK] OpenBodyMK
nestedOpenBody =
    let kSchema = KExists (WfKTy KMatchability) KMatchability
        dDiv = TyFix kSchema (TyVar EHere)
        dBody =
            TyLet
                KMatchability
                (TyCast TyMatch CRefl KMatchability)
                (TyVar EHere)
                fTyTMatchability
     in Nested (Push dDiv Base) dBody

-- | Drive 'progressMachine' for at most @fuel@ steps, returning (realSteps, quietReleases, finalValue).
runMachine ::
    foreach (sig :: Sig) (r :: Ty) (rt :: RTerm) ->
    Nat ->
    WfSig sig ->
    MachineState sig r rt ->
    Maybe (Tuple3 Nat Nat RTerm)
runMachine _ _ _ Zero _ _ = Nothing
runMachine sig r rt (Succ fuel) ws st = case progressMachine sig r rt ws st of
    MachineValue _ -> Just (Zero, Zero, rt)
    MachineSteps (Is out) _ (MachineTransition q st') -> case runMachine sig r out fuel ws st' of
        Nothing -> Nothing
        Just (steps, quiet, finalRt) -> Just (Succ steps, addNat q quiet, finalRt)

-- | General open BodyStep reflects ELet + silent ECast without forcing a diverging KTy package.
testOpenBodyDivergingFrame :: Bool
testOpenBodyDivergingFrame = case wfSig [] of
    Nothing -> False
    Just ws ->
        let divP = EFix (TExists ExplicitExists (KTy TMatchability) TMatchability) (EVar Zero)
            bodyE = ELet TMatchability (ECast (EMatch Matchable) (CoRefl TMatchability)) (EVar Zero)
         in case progressMachine [] TMatchability (eraseTerm bodyE) ws (Plain (Is [divP]) (Is bodyE) nestedOpenBody) of
                MachineSteps (Is out1) _ (MachineTransition Zero st1@(Plain (Is [_]) _ _)) ->
                    case progressMachine [] TMatchability out1 ws st1 of
                        MachineValue _ -> out1 == eraseTerm (EMatch Matchable)
                        _ -> False
                _ -> False

-- 7. Non-outermost Head release with non-empty parents (inner package depends on outer package).

type DemandInnerBody = ECaseMatch (EVar N0) TMatchability (EMatch Unmatchable) (EMatch Matchable)

nestedInnerHead :: Nested [] [] TMatchability [InnerM, OuterM] DemandInnerBody
nestedInnerHead =
    let kSchema = KExists (WfKTy KMatchability) KMatchability
        dOuter = TyPack kSchema (KTm (TyMatch :: HasType [] [] (EMatch Matchable) TMatchability) Refl) TyMatch
        dInner = TyPack kSchema (KVarT (EThere EHere)) (TyVar EHere)
        frames = Push dInner (Push dOuter Base)
        de = TyCaseMatch (TyVar EHere) (LiftedResult KMatchability) TyMatch TyMatch
     in Nested frames de

-- | Demanding an inner package whose payload is an outer value package pops both frames silently and reflects the case step.
testNonOutermostHeadRelease :: Bool
testNonOutermostHeadRelease = case wfSig [] of
    Nothing -> False
    Just ws ->
        let outerE = EPack (TExists ExplicitExists (KTy TMatchability) TMatchability) (TTm (EMatch Matchable)) (EMatch Matchable)
            innerE = EPack (TExists ExplicitExists (KTy TMatchability) TMatchability) (TVar (Succ Zero)) (EVar Zero)
            bodyE = ECaseMatch (EVar Zero) TMatchability (EMatch Unmatchable) (EMatch Matchable)
         in case reflectNestedStep [] TMatchability [innerE, outerE] bodyE ws nestedInnerHead (RSCase ReadyEnd LHere) of
                MachineTransition quiet (Plain (Is []) (Is eFinal) (Nested Base deFinal)) ->
                    quiet == Succ (Succ Zero)
                        && derivSize deFinal > 0
                        && eraseTerm eFinal == eraseTerm (EMatch Unmatchable)
                _ -> False

-- 8. Multi-frame ChainFocus -> DirectFocus -> Plain -> MachineValue with nonlinear siblings across 2 frames.

type OuterStep = ELet TMatchability (EMatch Matchable) (EPack SchemaMK (TTm (EMatch Matchable)) (EVar N0))
type InnerStep =
    ECaseMatch
        (EVar N0)
        SchemaMK
        (EPack SchemaMK (TVar N1) (EVar N0))
        (EPack SchemaMK (TVar N1) (EMatch Unmatchable))
type ChainBody = ECaseMatch (EVar N0) TMatchability (EVar N0) (EVar N2)

nestedChain :: Nested [] [] TMatchability [InnerStep, OuterStep] ChainBody
nestedChain =
    let kSchema = KExists (WfKTy KMatchability) KMatchability
        dOuter =
            TyLet
                KMatchability
                TyMatch
                (TyPack kSchema (KTm (TyMatch :: HasType [] [ETerm TMatchability] (EMatch Matchable) TMatchability) Refl) (TyVar EHere))
                (fTyTExists ExplicitExists (fKKTy fTyTMatchability) fTyTMatchability)
        dInner =
            TyCaseMatch
                (TyVar EHere)
                (LiftedResult kSchema)
                (TyPack kSchema (KVarT (EThere EHere)) (TyVar EHere))
                (TyPack kSchema (KVarT (EThere EHere)) TyMatch)
        frames = Push dInner (Push dOuter Base)
        de = TyCaseMatch (TyVar EHere) (LiftedResult KMatchability) (TyVar EHere) (TyVar (EThere (EThere EHere)))
     in Nested frames de

-- | Multi-frame ChainFocus steps outer package beneath inner package, preserves nonlinear siblings, and runs to MachineValue.
testMultiFrameChainFocus :: Bool
testMultiFrameChainFocus = case wfSig [] of
    Nothing -> False
    Just ws ->
        let outerE =
                ELet
                    TMatchability
                    (EMatch Matchable)
                    (EPack (TExists ExplicitExists (KTy TMatchability) TMatchability) (TTm (EMatch Matchable)) (EVar Zero))
            innerE =
                ECaseMatch
                    (EVar Zero)
                    (TExists ExplicitExists (KTy TMatchability) TMatchability)
                    (EPack (TExists ExplicitExists (KTy TMatchability) TMatchability) (TVar (Succ Zero)) (EVar Zero))
                    (EPack (TExists ExplicitExists (KTy TMatchability) TMatchability) (TVar (Succ Zero)) (EMatch Unmatchable))
            bodyE = ECaseMatch (EVar Zero) TMatchability (EVar Zero) (EVar (Succ (Succ Zero)))
            fuel = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
         in case progressMachine [] TMatchability (closeFrames [innerE, outerE] (eraseTerm bodyE)) ws (Plain (Is [innerE, outerE]) (Is bodyE) nestedChain) of
                MachineSteps (Is out1) _ (MachineTransition Zero st1@(Focused _ _ _ _ ChainFocus{})) ->
                    case runMachine [] TMatchability out1 fuel ws st1 of
                        Just (Succ _, Succ (Succ _), finalRt) -> finalRt == eraseTerm (EMatch Matchable)
                        _ -> False
                _ -> False

-- 9. Polymorphic KTy callback consumer evaluated lazily through open BodyStep and DirectFocus.

type CallbackBody = EApp (ETApp (ETLam (KTy TMatchability) (ELam TMatchability (EVar N0))) (TVar N1)) (EVar N0)

nestedCallback :: Nested [] [] TMatchability [OuterStep] CallbackBody
nestedCallback =
    let kSchema = KExists (WfKTy KMatchability) KMatchability
        dOuter =
            TyLet
                KMatchability
                TyMatch
                (TyPack kSchema (KTm (TyMatch :: HasType [] [ETerm TMatchability] (EMatch Matchable) TMatchability) Refl) (TyVar EHere))
                (fTyTExists ExplicitExists (fKKTy fTyTMatchability) fTyTMatchability)
        dLam =
            TyTLam
                (WfKTy KMatchability)
                (KArr (KTm TyMatch Refl) KMatchability KMatchability)
                (TyLam KMatchability (TyVar EHere) fTyTMatchability)
        dBody = TyApp (TyTApp dLam (KVarT (EThere EHere))) (TyVar EHere)
     in Nested (Push dOuter Base) dBody

-- | Polymorphic KTy continuation evaluates open type/term beta steps before focusing the package lazily.
testPolymorphicKTyCallback :: Bool
testPolymorphicKTyCallback = case wfSig [] of
    Nothing -> False
    Just ws ->
        let outerE =
                ELet
                    TMatchability
                    (EMatch Matchable)
                    (EPack (TExists ExplicitExists (KTy TMatchability) TMatchability) (TTm (EMatch Matchable)) (EVar Zero))
            bodyE = EApp (ETApp (ETLam (KTy TMatchability) (ELam TMatchability (EVar Zero))) (TVar (Succ Zero))) (EVar Zero)
            fuel = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
         in case runMachine [] TMatchability (closeFrames [outerE] (eraseTerm bodyE)) fuel ws (Plain (Is [outerE]) (Is bodyE) nestedCallback) of
                Just (Succ (Succ (Succ Zero)), _, finalRt) -> finalRt == eraseTerm (EMatch Matchable)
                _ -> False

-- | Runtime test list for exhaustive lexical focus and arbitrary-depth frame release.
lexicalFocusTests :: List (Tuple2 String Bool)
lexicalFocusTests =
    [ ("cast-headed consumer preserves nonlinear sibling across focus and release", testCastHeadNonlinear)
    , ("strict constructor field strips preceding silent cast before releasing focus", testStrictFieldCast)
    , ("retained match reflects focused cast-wrapped package via CoStep", testRetainedCaseFocus)
    , ("valued single frame releases silently via Quiet and reflects step", testValuedSingleRelease)
    , ("nested two-frame release pops outer package beneath dependent inner frame", testNestedDepthRelease)
    , ("general open BodyStep reflects ELet and ECast under diverging KTy frame", testOpenBodyDivergingFrame)
    , ("non-outermost Head release pops outer then inner dependent frames silently", testNonOutermostHeadRelease)
    , ("multi-frame ChainFocus steps nested packages with nonlinear siblings to MachineValue", testMultiFrameChainFocus)
    , ("polymorphic KTy callback steps lazily through open BodyStep and DirectFocus", testPolymorphicKTyCallback)
    ]
