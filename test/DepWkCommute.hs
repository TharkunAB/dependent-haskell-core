{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Compile-time and runtime tests for the commutation lemmas of
"DHCore.Dep.Logical.WkCommute".

Each test lemma composes several commutation lemmas at an open weakening
@w@, as a Kripke proof does. The runtime test forces the composed proofs at
closed weakenings that use all three constructors of 'Wk'. See
Note [Commuting weakenings with the syntax] in
"DHCore.Dep.Logical.WkCommute".
-}
module DepWkCommute (wkCommuteTests) where

import DHCore.Dep.Logical.Wk (Wk (..), wkCoAt (..), wkEAt (..), wkTyAt (..), wkVarAt (..))
import DHCore.Dep.Logical.WkCommute (
    wkEAtApp,
    wkEAtCon,
    wkEAtLam,
    wkEAtMatch,
    wkEAtVar,
    wkEsAtCons,
    wkEsAtNil,
    wkKindAtFun,
    wkKindAtType,
    wkRArgsAtConsNom,
    wkRArgsAtNil,
    wkTyAtAll,
    wkTyAtMatchability,
    wkTyAtTm,
    wkTyAtVar,
    wkTysAtCons,
    wkTysAtNil,
 )
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), SlotTag (..), TermMode (..), Ty (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | A lambda with a body under one binder, weakened at an open weakening.
lamAppVar ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkEAt w c (ELam ModeP TMultMany (TVar Zero) (EApp (EVar Zero) (EVar (Succ Zero))))
        :~: ELam
                ModeP
                (wkTyAt w c TMultMany)
                (TVar (wkVarAt w c Zero))
                (EApp (EVar (wkVarAt w (Succ c) Zero)) (EVar (wkVarAt w (Succ c) (Succ Zero))))
lamAppVar w =
    case wkEAtLam @c @ModeP @TMultMany @(TVar Zero) @(EApp (EVar Zero) (EVar (Succ Zero))) w of
        Refl -> case wkTyAtVar @c @Zero w of
            Refl -> case wkEAtApp @(Succ c) @(EVar Zero) @(EVar (Succ Zero)) w of
                Refl -> case wkEAtVar @(Succ c) @Zero w of
                    Refl -> case wkEAtVar @(Succ c) @(Succ Zero) w of
                        Refl -> Refl

-- | A forall type with a binder kind, weakened at an open weakening.
allFunVar ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkTyAt w c (TAll ModeP TMatchability (KFun TMatchability KType KType) (TVar Zero))
        :~: TAll ModeP TMatchability (KFun TMatchability KType KType) (TVar (wkVarAt w (Succ c) Zero))
allFunVar w =
    case wkTyAtAll @c @ModeP @TMatchability @(KFun TMatchability KType KType) @(TVar Zero) w of
        Refl -> case wkTyAtMatchability @c w of
            Refl -> case wkKindAtFun @c @TMatchability @KType @KType w of
                Refl -> case wkKindAtType @c w of
                    Refl -> case wkKindAtType @(Succ c) w of
                        Refl -> case wkTyAtVar @(Succ c) @Zero w of
                            Refl -> Refl

-- | A saturated constructor with one slot of each list, weakened at an open weakening.
conSlots ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkEAt
        w
        c
        ( ECon
            (Succ Zero)
            Zero
            (TVar Zero : [])
            (TagCo : TagTm : [])
            []
            (RANom (CoRefl (TVar Zero)) : [])
            (EVar Zero : [])
        )
        :~: ECon
                (Succ Zero)
                Zero
                (TVar (wkVarAt w c Zero) : [])
                (TagCo : TagTm : [])
                []
                (RANom (wkCoAt w c (CoRefl (TVar Zero))) : [])
                (EVar (wkVarAt w c Zero) : [])
conSlots w =
    case wkEAtCon
        @c
        @(Succ Zero)
        @Zero
        @(TVar Zero : [])
        @(TagCo : TagTm : [])
        @[]
        @(RANom (CoRefl (TVar Zero)) : [])
        @(EVar Zero : [])
        w of
        Refl -> case wkTysAtCons @c @(TVar Zero) @[] w of
            Refl -> case wkTyAtVar @c @Zero w of
                Refl -> case wkTysAtNil @c w of
                    Refl -> case wkRArgsAtConsNom @c @(CoRefl (TVar Zero)) @[] w of
                        Refl -> case wkRArgsAtNil @c w of
                            Refl -> case wkEsAtCons @c @(EVar Zero) @[] w of
                                Refl -> case wkEsAtNil @c w of
                                    Refl -> case wkEAtVar @c @Zero w of
                                        Refl -> Refl

-- | The matchability type of the lambda rules does not change under a weakening.
tmUnmatchable ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkTyAt w c (TTm (EMatch Unmatchable)) :~: TTm (EMatch Unmatchable)
tmUnmatchable w = case wkTyAtTm @c @(EMatch Unmatchable) w of
    Refl -> case wkEAtMatch @c @Unmatchable w of
        Refl -> Refl

-- | Force the composed proofs at closed weakenings and cutoffs.
testComposed :: Bool
testComposed =
    and
        [ case lamAppVar @Zero (WkStep (WkLift (WkStep WkId))) of Refl -> True
        , case lamAppVar @(Succ Zero) (WkLift (WkStep WkId)) of Refl -> True
        , case allFunVar @Zero (WkLift (WkStep (WkStep WkId))) of Refl -> True
        , case allFunVar @(Succ Zero) (WkStep (WkLift WkId)) of Refl -> True
        , case conSlots @Zero (WkStep (WkLift (WkStep WkId))) of Refl -> True
        , case conSlots @(Succ Zero) WkId of Refl -> True
        , case tmUnmatchable @Zero (WkStep (WkLift (WkStep WkId))) of Refl -> True
        ]

-- | All tests of the commutation lemmas.
wkCommuteTests :: List (Tuple2 String Bool)
wkCommuteTests =
    [ ("WkCommute: the lemmas compose at an open weakening (lambda, forall, constructor, matchability type) and reduce at closed ones", testComposed)
    ]
