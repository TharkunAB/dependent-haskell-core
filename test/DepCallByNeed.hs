{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and compile-time tests for call-by-need soundness and progress
("DHCore.Dep.EraseThm.CallByNeed").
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
    SameHead (..),
    flatten,
    needProgress,
    needSound,
    needSoundPar,
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..), substRTerm)
import DHCore.Dep.EraseThm.Step (RStep (..), RValue (..), rStepOf)
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

type ConFalse = RCon Zero Zero [] []
type ConTrue = RCon Zero (Succ Zero) [] []
type IdLam = RLam (RVar Zero)
type Thunk = RApp IdLam ConTrue
type Body = RCase (RVar Zero) [ConFalse, RVar Zero]
type SharedStart = RApp (RLam Body) Thunk
type SharedAns = RLet ConTrue (RLet ConTrue ConTrue)

-- | Count steps in a call-by-need reduction trace.
needLen :: NeedStepsTo a b -> Nat
needLen StarRefl = Zero
needLen (StarStep _ rest) = Succ (needLen rest)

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

-- | Runtime test list for call-by-need soundness and progress.
callByNeedTests :: List (Tuple2 String Bool)
callByNeedTests =
    [ ("call-by-need shares thunk across two uses and preserves observable head", testSharedThunkMemoization)
    , ("call-by-need progress forces outer shared thunk through nested RLet", testNestedProgress)
    , ("call-by-need fixpoint allocates shared RLet and preserves head", testFixpointSharing)
    , ("call-by-need floats RLet out of application head preserving flatten", testLiftAppSound)
    ]
