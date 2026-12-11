{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and compile-time tests for call-by-need soundness, progress,
'ParR' confluence, standardization, and full adequacy
("DHCore.Dep.EraseThm.CallByNeed" and "DHCore.Dep.EraseThm.CallByNeed.Adequacy").
-}
module DepCallByNeed (callByNeedTests) where

import DHCore.Dep.EraseThm.CallByNeed (
    Answer (..),
    NeedCanStep (..),
    NeedCtx (..),
    NeedCtxReady (..),
    NeedSoundResult (..),
    NeedStep (..),
    NeedStepsTo,
    ParR (..),
    ParRs (..),
    SameHead (..),
    flatten,
    needProgress,
    needSound,
    needSoundPar,
 )
import DHCore.Dep.EraseThm.CallByNeed.Adequacy (
    NeedAdequate (..),
    NeedAdequateFlatten (..),
    NeedCompleteResult (..),
    NeedSoundRStepResult (..),
    devR,
    needAdequate,
    needAdequateFlatten,
    needComplete,
    needCompleteDirect,
    needSoundRStep,
    parRConfluent,
    parRTriangle,
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..), substRTerm)
import DHCore.Dep.EraseThm.Step (RStep (..), RStepsTo, RValue (..), rStepOf)
import DHCore.Dep.Prim (Binary (..), PrimLit (..), Signed (..))
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.StrictFields (FieldStep (..), FieldsReady (..))
import DHCore.Dep.Syntax (IntWidth (..), SlotTag (..), TermMode (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

type ConFalse = RCon Zero Zero [] []
type ConTrue = RCon Zero (Succ Zero) [] []
type IdLam = RLam (RVar Zero)
type Thunk = RApp IdLam ConTrue
type Body = RCase (RVar Zero) [ConFalse, RVar Zero]
type SharedStart = RApp (RLam Body) Thunk
type SharedAns = RLet ConTrue (RLet ConTrue ConTrue)

-- | Verify a 'SameHead' proof against 'ConTrue' (peeling any enclosing 'RLet' frames).
sameHeadTrue :: SameHead b ConTrue -> Bool
sameHeadTrue SHCon = True
sameHeadTrue (SHLet sh) = sameHeadTrue sh

-- | Count steps in a call-by-need reduction trace.
needLen :: NeedStepsTo a b -> Nat
needLen StarRefl = Zero
needLen (StarStep _ rest) = Succ (needLen rest)

-- | Count steps in a call-by-name reduction trace.
rLen :: RStepsTo a b -> Nat
rLen StarRefl = Zero
rLen (StarStep _ rest) = Succ (rLen rest)

-- | Count steps in a parallel reduction trace.
parLen :: Star ParR a b -> Nat
parLen StarRefl = Zero
parLen (StarStep _ rest) = Succ (parLen rest)

-- | Shared argument thunk evaluates once in place, then dereferences at two uses.
sharedTrace :: NeedStepsTo SharedStart SharedAns
sharedTrace =
    StarStep
        NBeta
        ( StarStep
            (NForce (Is (NCCase NCHole [RCon Zero Zero [] [], RVar Zero])) (NCRCase NCRHole) NBeta)
            ( StarStep
                NLiftLet
                ( StarStep
                    (NDeref (Is (NCLetRhs NCHole (NCCase NCHole [RCon Zero Zero [] [], RVar Zero]))) (RVCon ReadyEnd) (NCRLetRhs NCRHole (NCRCase NCRHole)))
                    ( StarStep
                        (NLetBody (NDeref (Is (NCCase NCHole [RCon Zero Zero [] [], RVar Zero])) (RVCon ReadyEnd) (NCRCase NCRHole)))
                        ( StarStep
                            (NLetBody (NLetBody (NCase ReadyEnd (LThere LHere))))
                            ( StarStep
                                (NLetBody (NDeref (Is NCHole) (RVCon ReadyEnd) NCRHole))
                                StarRefl
                            )
                        )
                    )
                )
            )
        )

-- | Call-by-name trace on 'SharedStart' evaluates the duplicated thunk twice.
sharedCbnTrace :: RStepsTo SharedStart ConTrue
sharedCbnTrace =
    StarStep
        RSBeta
        ( StarStep
            (RSCaseScrut RSBeta)
            ( StarStep
                (RSCase ReadyEnd (LThere LHere))
                (StarStep RSBeta StarRefl)
            )
        )

testSharedThunkMemoization :: Bool
testSharedThunkMemoization =
    case needSound
        (RApp (RLam (RCase (RVar Zero) [RCon Zero Zero [] [], RVar Zero])) (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])))
        (RLet (RCon Zero (Succ Zero) [] []) (RLet (RCon Zero (Succ Zero) [] []) (RCon Zero (Succ Zero) [] [])))
        sharedTrace
        (AnsLet (AnsLet (AnsVal (RVCon ReadyEnd)))) of
        NeedSoundResult _ (RVCon ReadyEnd) (SHLet (SHLet SHCon)) ->
            needLen sharedTrace == Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                && flatten (RLet (RCon Zero (Succ Zero) [] []) (RLet (RCon Zero (Succ Zero) [] []) (RCon Zero (Succ Zero) [] [])))
                    == RCon Zero (Succ Zero) [] []

-- | Call-by-need progress locates the demanded thunk through nested shared RLet frames.
testNestedProgress :: Bool
testNestedProgress =
    let conTrue = RCon Zero (Succ Zero) [] []
        conFalse = RCon Zero Zero [] []
     in case needProgress
            (RLet (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])) (RLet (RVar Zero) (RCase (RVar Zero) [RCon Zero Zero [] [], RCon Zero (Succ Zero) [] []])))
            (RSCaseScrut RSBeta) of
            NeedCanStep (Is next) st ->
                case needSoundPar
                    (RLet (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])) (RLet (RVar Zero) (RCase (RVar Zero) [RCon Zero Zero [] [], RCon Zero (Succ Zero) [] []])))
                    next
                    st of
                    _ ->
                        next == RLet (RLet conTrue (RVar Zero)) (RLet (RVar Zero) (RCase (RVar Zero) [conFalse, conTrue]))
                            && rStepOf (flatten (RLet (RApp (RLam (RVar Zero)) conTrue) (RLet (RVar Zero) (RCase (RVar Zero) [conFalse, conTrue]))))
                                == Just (flatten next)

-- | Call-by-need fixpoint shares RFix via RLet and progress matches flatten.
testFixpointSharing :: Bool
testFixpointSharing =
    case needProgress (RFix (RCon Zero (Succ Zero) [] [])) RSFix of
        NeedCanStep (Is next) NFix ->
            case needSound (RFix (RCon Zero (Succ Zero) [] [])) next (StarStep NFix StarRefl) (AnsLet (AnsVal (RVCon ReadyEnd))) of
                NeedSoundResult _ (RVCon ReadyEnd) (SHLet SHCon) ->
                    next == RLet (RFix (RCon Zero (Succ Zero) [] [])) (RCon Zero (Succ Zero) [] [])
                        && flatten next == RCon Zero (Succ Zero) [] []

-- | Administrative RLet floating out of an application head preserves flatten exactly.
testLiftAppSound :: Bool
testLiftAppSound =
    case needProgress (RApp (RLet (RCon Zero (Succ Zero) [] []) (RLam (RVar Zero))) (RCon Zero (Succ Zero) [] [])) RSBeta of
        NeedCanStep (Is next) NLiftApp ->
            next == RLet (RCon Zero (Succ Zero) [] []) (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] []))
                && flatten next == flatten (RApp (RLet (RCon Zero (Succ Zero) [] []) (RLam (RVar Zero))) (RCon Zero (Succ Zero) [] []))
                && substRTerm Zero (RCon Zero (Succ Zero) [] []) (RVar Zero) == RCon Zero (Succ Zero) [] []
        _ -> False

-- | Overlapping beta peak on 'SharedStart' joins via 'parRTriangle' and 'parRConfluent'.
testParRConfluence :: Bool
testParRConfluence =
    let leftStep :: ParR SharedStart (RApp (RLam Body) ConTrue)
        leftStep = PRApp (PRLam (PRCase PRVar (PRsCons (PRCon PRsNil) (PRsCons PRVar PRsNil)))) (PRBeta PRVar (PRCon PRsNil))
        rightStep :: ParR SharedStart (RCase Thunk [ConFalse, Thunk])
        rightStep = PRBeta (PRCase PRVar (PRsCons (PRCon PRsNil) (PRsCons PRVar PRsNil))) (PRApp (PRLam PRVar) (PRCon PRsNil))
     in case parRTriangle
            (RApp (RLam (RCase (RVar Zero) [RCon Zero Zero [] [], RVar Zero])) (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])))
            leftStep of
            _ -> case parRTriangle
                (RApp (RLam (RCase (RVar Zero) [RCon Zero Zero [] [], RVar Zero])) (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])))
                rightStep of
                _ -> case parRConfluent
                    (RApp (RLam (RCase (RVar Zero) [RCon Zero Zero [] [], RVar Zero])) (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])))
                    (StarStep leftStep StarRefl)
                    (StarStep rightStep StarRefl) of
                    MkJoin jl jr ->
                        parLen jl == Succ Zero
                            && parLen jr == Succ Zero
                            && devR (RApp (RLam (RCase (RVar Zero) [RCon Zero Zero [] [], RVar Zero])) (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])))
                                == RCase (RCon Zero (Succ Zero) [] []) [RCon Zero Zero [] [], RCon Zero (Succ Zero) [] []]

-- | Standardization extracts a certified 'RStepsTo' trace from a call-by-need trace.
testNeedSoundToRStep :: Bool
testNeedSoundToRStep =
    case needSoundRStep
        (RApp (RLam (RCase (RVar Zero) [RCon Zero Zero [] [], RVar Zero])) (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])))
        (RLet (RCon Zero (Succ Zero) [] []) (RLet (RCon Zero (Succ Zero) [] []) (RCon Zero (Succ Zero) [] [])))
        sharedTrace
        (AnsLet (AnsLet (AnsVal (RVCon ReadyEnd)))) of
        NeedSoundRStepResult (Is v) rsteps rv _ (SHLet (SHLet SHCon)) -> case rv of
            RVCon ReadyEnd ->
                v == RCon Zero (Succ Zero) [] []
                    && rLen rsteps == Succ (Succ (Succ (Succ Zero)))

-- | Converse termination transfer synthesizes a certified call-by-need trace from call-by-name 'RStepsTo'.
testNeedCompleteShared :: Bool
testNeedCompleteShared =
    case needCompleteDirect
        (RApp (RLam (RCase (RVar Zero) [RCon Zero Zero [] [], RVar Zero])) (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])))
        (RCon Zero (Succ Zero) [] [])
        sharedCbnTrace
        (RVCon ReadyEnd) of
        NeedCompleteResult (Is ans) nsteps isAns sh ->
            case needSoundRStep
                (RApp (RLam (RCase (RVar Zero) [RCon Zero Zero [] [], RVar Zero])) (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])))
                ans
                nsteps
                isAns of
                NeedSoundRStepResult (Is v') rsteps' _ _ _ ->
                    sameHeadTrue sh
                        && flatten ans == RCon Zero (Succ Zero) [] []
                        && v' == RCon Zero (Succ Zero) [] []
                        && rLen rsteps' == Succ (Succ (Succ (Succ Zero)))
                        && needLen nsteps /= Zero

-- | Two-way adequacy round-trips on nested shared 'RLet' frames and 'RFix'.
testNeedAdequateNestedAndFix :: Bool
testNeedAdequateNestedAndFix =
    let okNested =
            case needAdequateFlatten
                (RLet (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] [])) (RLet (RVar Zero) (RCase (RVar Zero) [RCon Zero Zero [] [], RVar Zero]))) of
                NeedAdequateFlatten fwd bwd ->
                    case bwd
                        (RCon Zero (Succ Zero) [] [])
                        (StarStep (RSCaseScrut RSBeta) (StarStep (RSCase ReadyEnd (LThere LHere)) (StarStep RSBeta StarRefl)))
                        (RVCon ReadyEnd) of
                        NeedCompleteResult (Is ans) nsteps isAns sh ->
                            case fwd ans nsteps isAns of
                                NeedSoundRStepResult (Is v') rsteps' _ _ _ ->
                                    sameHeadTrue sh
                                        && flatten ans == RCon Zero (Succ Zero) [] []
                                        && v' == RCon Zero (Succ Zero) [] []
                                        && rLen rsteps' == Succ (Succ (Succ Zero))
                                        && needLen nsteps /= Zero
        okFix =
            case needAdequate (RFix (RCon Zero (Succ Zero) [] [])) of
                NeedAdequate fwd bwd ->
                    case bwd (RCon Zero (Succ Zero) [] []) (StarStep RSFix StarRefl) (RVCon ReadyEnd) of
                        NeedCompleteResult (Is ans) nsteps isAns sh ->
                            case fwd ans nsteps isAns of
                                NeedSoundRStepResult (Is v') rsteps' _ _ _ ->
                                    sameHeadTrue sh
                                        && flatten ans == RCon Zero (Succ Zero) [] []
                                        && v' == RCon Zero (Succ Zero) [] []
                                        && rLen rsteps' == Succ Zero
                                        && needLen nsteps /= Zero
     in okNested && okFix

-- | Converse termination transfer handles strict primitive constructor fields and 'RCaseLit' under shared 'RLet'.
testNeedCompleteStrictPrimAndCaseLit :: Bool
testNeedCompleteStrictPrimAndCaseLit =
    let okStrict =
            case needComplete
                (RLet (RApp (RLam (RVar Zero)) (RLit (LInt (Nonnegative BZero)))) (RCon Zero Zero [TagPrim] [RVar Zero]))
                (RCon Zero Zero [TagPrim] [RLit (LInt (Nonnegative BZero))])
                (StarStep (RSConField (FieldHere RSBeta)) StarRefl)
                (RVCon (ReadyPrim ReadyEnd)) of
                NeedCompleteResult (Is ans) nsteps _ _ ->
                    flatten ans == RCon Zero Zero [TagPrim] [RLit (LInt (Nonnegative BZero))]
                        && needLen nsteps /= Zero
        okCaseLit =
            case needComplete
                (RCaseLit (RLet (RApp (RLam (RVar Zero)) (RLit (LInt (Nonnegative BZero)))) (RVar Zero)) [LInt (Nonnegative BZero)] [RCon Zero (Succ Zero) [] []] (RCon Zero Zero [] []))
                (RCon Zero (Succ Zero) [] [])
                (StarStep (RSCaseLitScrut RSBeta) (StarStep RSLitCase StarRefl))
                (RVCon ReadyEnd) of
                NeedCompleteResult (Is ans) nsteps _ _ ->
                    flatten ans == RCon Zero (Succ Zero) [] []
                        && needLen nsteps /= Zero
     in okStrict && okCaseLit

-- | Lifting a shared thunk from either strict operand preserves addition.
testNeedCompleteIntAdd :: Bool
testNeedCompleteIntAdd =
    let one = RLit (LInt (Nonnegative (B1 BZero)))
        two = RLit (LInt (Nonnegative (B2 BZero)))
        thunk = RLet (RApp (RLam (RVar Zero)) one) (RVar Zero)
        left = RIntAdd Int32Bits thunk one
        right = RIntAdd Int32Bits one thunk
        okLeft = case needComplete left two (StarStep (RSIntAddLeft RSBeta) (StarStep RSIntAddValues StarRefl)) RVLit of
            NeedCompleteResult (Is ans) steps _ _ -> flatten ans == two && needLen steps /= Zero
        okRight = case needComplete right two (StarStep (RSIntAddRight RSBeta) (StarStep RSIntAddValues StarRefl)) RVLit of
            NeedCompleteResult (Is ans) steps _ _ -> flatten ans == two && needLen steps /= Zero
     in okLeft && okRight

-- | Runtime test list for call-by-need soundness, confluence, standardization, and adequacy.
callByNeedTests :: List (Tuple2 String Bool)
callByNeedTests =
    [ ("call-by-need shares thunk across two uses and preserves observable head", testSharedThunkMemoization)
    , ("call-by-need progress forces outer shared thunk through nested RLet", testNestedProgress)
    , ("call-by-need fixpoint allocates shared RLet and preserves head", testFixpointSharing)
    , ("call-by-need floats RLet out of application head preserving flatten", testLiftAppSound)
    , ("ParR overlapping beta peak joins via Takahashi complete development", testParRConfluence)
    , ("standardization extracts certified RStepsTo trace from call-by-need trace", testNeedSoundToRStep)
    , ("call-by-need completeness synthesizes Answer trace from call-by-name RStepsTo", testNeedCompleteShared)
    , ("two-way call-by-need adequacy round-trips on nested RLet and RFix", testNeedAdequateNestedAndFix)
    , ("call-by-need completeness handles strict primitive fields and RCaseLit under RLet", testNeedCompleteStrictPrimAndCaseLit)
    , ("call-by-need completeness preserves both strict Int addition operands", testNeedCompleteIntAdd)
    ]
