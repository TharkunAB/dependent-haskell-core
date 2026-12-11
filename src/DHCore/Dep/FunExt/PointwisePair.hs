{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Compose two retained pointwise matches for a nominal Pair cast.
module DHCore.Dep.FunExt.PointwisePair (
    PointwiseWitnessAt,
    pointwiseWitnessAt,
    PairCast,
    PairCases,
    pairCases,
    OpenPairTransport (..),
    openPairTransport,
) where

import DHCore.Dep.FunExt.PointwiseNominal (NominalEqualityDecl)
import DHCore.Dep.FunExt.PointwiseOpen (OpenPointwiseMatch (..), matchAtTarget)
import DHCore.Dep.Lemmas (substShiftCo, substShiftE, substShiftTy)
import DHCore.Dep.Logical.NbE (SubList, lenEntries (..))
import DHCore.Dep.Logical.Neutral (Ne)
import DHCore.Dep.Logical.Open.Fundamental (fundamentalO)
import DHCore.Dep.Logical.Open.Relation (Red0O, World, worldNoCoer)
import DHCore.Dep.Logical.Open.SemSub (SemSub, semSubToSubOk)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (skel0 (..))
import DHCore.Dep.Logical.SubAction (actEAt, actTyAt)
import DHCore.Dep.Logical.SubActionCon (actTyAtConApp, actTysAtCons, actTysAtNil)
import DHCore.Dep.Logical.SubstCompose (hasTypeSubstList)
import DHCore.Dep.Logical.Typing (Level (L0), LogicalHasType, logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (WkId))
import DHCore.Dep.Roles (LeastRoles)
import DHCore.Dep.Sig (Is (..), Lookup, RoleTable, Sig)
import DHCore.Dep.Step (StepsTo)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (CoHas, Entry, HasType, WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A checked pointwise witness and its semantic result in the target world.
type PointwiseWitnessAt :: Sig -> RoleTable -> List Entry -> Nat -> Expr -> Ty -> Ty -> Ty -> Type
data PointwiseWitnessAt sig rt g d proof a lhs rhs where
    PointwiseWitnessAt ::
        HasType sig g proof (tConApp d [a, lhs, rhs]) ->
        Red0O sig rt (skel0 sig rt (tConApp d [a, lhs, rhs])) g proof ->
        PointwiseWitnessAt sig rt g d proof a lhs rhs

-- | Instantiate a checked open witness with its own semantic substitution.
pointwiseWitnessAt ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (d :: Nat) (proof :: Expr) (a :: Ty) (lhs :: Ty) (rhs :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g L0 proof (tConApp d [a, lhs, rhs]) ->
    PointwiseWitnessAt
        sig rt gt d
        (actEAt (lenEntries gt) Zero sl proof)
        (actTyAt (lenEntries gt) Zero sl a)
        (actTyAt (lenEntries gt) Zero sl lhs)
        (actTyAt (lenEntries gt) Zero sl rhs)
pointwiseWitnessAt sig rt gt g sl d proof a lhs rhs ws ls lr wd ss typed =
    let n = lenEntries gt
     in case actTyAtConApp n Zero sl d [a, lhs, rhs] of
            Refl -> case actTysAtCons n Zero sl a [lhs, rhs] of
                Refl -> case actTysAtCons n Zero sl lhs [rhs] of
                    Refl -> case actTysAtCons n Zero sl rhs [] of
                        Refl -> case actTysAtNil n Zero sl of
                            Refl ->
                                PointwiseWitnessAt
                                    (hasTypeSubstList sig gt g sl [] proof (semSubToSubOk ss) (logicalToHasType sig typed))
                                    (fundamentalO sig rt ws ls lr gt g sl L0 proof (tConApp d [a, lhs, rhs]) wd ss typed)

-- | The residual cast. The equations supplied by the witnesses are right to left.
type PairCast pair payload co1 co2 =
    ECastR payload (RCoSub (CoCon pair [CoSym co1, CoSym co2]))

-- | The inner case once the outer equation has replaced slot one in its arm.
type PairRest pair payload q proof out lhs rhs co =
    ECase q proof out [ECoLam rhs lhs (PairCast pair (shiftE Zero payload) (shiftCo Zero co) (CoVar Zero))]

-- | The original inner case, under the outer equation binder.
type PairInner pair payload q proof out lhs rhs =
    ECase (shiftTy Zero q) (shiftE Zero proof) (shiftTy Zero out)
        [ ECoLam (shiftTy Zero rhs) (shiftTy Zero lhs)
            (PairCast pair (shiftE (Succ Zero) (shiftE Zero payload)) (CoVar (Succ Zero)) (CoVar Zero))
        ]

-- | The two cases and their arm, in the order used by the retained transport.
type PairCases pair payload q1 proof1 lhs1 rhs1 q2 proof2 lhs2 rhs2 =
    ECase q1 proof1 (tConApp pair [rhs1, rhs2])
        [ECoLam rhs1 lhs1 (PairInner pair payload q2 proof2 (tConApp pair [rhs1, rhs2]) lhs2 rhs2)]

-- | Reify the exact body shape used by the transport theorem.
pairCases ::
    foreach
        (pair :: Nat) (payload :: Expr)
        (q1 :: Ty) (proof1 :: Expr) (lhs1 :: Ty) (rhs1 :: Ty)
        (q2 :: Ty) (proof2 :: Expr) (lhs2 :: Ty) (rhs2 :: Ty) ->
    Is (PairCases pair payload q1 proof1 lhs1 rhs1 q2 proof2 lhs2 rhs2)
pairCases pair payload q1 proof1 lhs1 rhs1 q2 proof2 lhs2 rhs2 =
    let out = tConApp pair [rhs1, rhs2]
     in Is
            ( ECase q1 proof1 out
                [ ECoLam rhs1 lhs1
                    ( ECase (shiftTy Zero q2) (shiftE Zero proof2) (shiftTy Zero out)
                        [ ECoLam (shiftTy Zero rhs2) (shiftTy Zero lhs2)
                            (ECastR (shiftE (Succ Zero) (shiftE Zero payload)) (RCoSub (CoCon pair [CoSym (CoVar (Succ Zero)), CoSym (CoVar Zero)])))
                        ]
                    )
                ]
            )

{- Note [The two Pair coercion slots]
-------------------------------------
The arm takes the older equation from slot one and the newer equation from
slot zero. The first beta step replaces slot one by the selected equation
weakened under the remaining binder. The second beta step removes that
weakening. The two equations below give the exact syntax of both steps.
The preservation theorem in matchAtTarget supplies the two arm typings.
-}

-- | Substitute the first selected equation under the second binder.
firstSlot ::
    foreach (pair :: Nat) (payload :: Expr) (q :: Ty) (proof :: Expr) (out :: Ty) (lhs :: Ty) (rhs :: Ty) (co :: Co) ->
    substE Zero (coerRepl co) (PairInner pair payload q proof out lhs rhs)
        :~: PairRest pair payload q proof out lhs rhs co
firstSlot _ payload q proof out lhs rhs co =
    let r = coerRepl co
     in case substShiftTy Zero r q of
            Refl -> case substShiftE Zero r proof of
                Refl -> case substShiftTy Zero r out of
                    Refl -> case substShiftTy Zero r rhs of
                        Refl -> case substShiftTy Zero r lhs of
                            Refl -> case substShiftE (Succ Zero) (shiftRepl Zero r) (shiftE Zero payload) of
                                Refl -> Refl

-- | Substitute the second selected equation and remove the first equation's weakening.
secondSlot ::
    foreach (pair :: Nat) (payload :: Expr) (co1 :: Co) (co2 :: Co) ->
    substE Zero (coerRepl co2) (PairCast pair (shiftE Zero payload) (shiftCo Zero co1) (CoVar Zero))
        :~: PairCast pair payload co1 co2
secondSlot _ payload co1 co2 =
    case substShiftE Zero (coerRepl co2) payload of
        Refl -> case substShiftCo Zero (coerRepl co2) co1 of
            Refl -> Refl

-- | A typed trace stops at the first neutral case or reaches the exact Pair cast.
type OpenPairTransport :: Sig -> List Entry -> Expr -> Nat -> Expr -> Ty -> Ty -> Ty -> Ty -> Type
data OpenPairTransport sig g source pair payload lhs1 rhs1 lhs2 rhs2 where
    PairFirstNeutral ::
        foreach (n :: Expr) ->
        Ne sig g n ->
        StepsTo sig g source n ->
        HasType sig g n (tConApp pair [rhs1, rhs2]) ->
        OpenPairTransport sig g source pair payload lhs1 rhs1 lhs2 rhs2
    PairSecondNeutral ::
        foreach (co1 :: Co) (n :: Expr) ->
        CoHas sig g co1 rhs1 lhs1 ->
        Ne sig g n ->
        StepsTo sig g source n ->
        HasType sig g n (tConApp pair [rhs1, rhs2]) ->
        OpenPairTransport sig g source pair payload lhs1 rhs1 lhs2 rhs2
    PairTransported ::
        foreach (co1 :: Co) (co2 :: Co) ->
        CoHas sig g co1 rhs1 lhs1 ->
        CoHas sig g co2 rhs2 lhs2 ->
        StepsTo sig g source (PairCast pair payload co1 co2) ->
        HasType sig g (PairCast pair payload co1 co2) (tConApp pair [rhs1, rhs2]) ->
        OpenPairTransport sig g source pair payload lhs1 rhs1 lhs2 rhs2

-- | Use the two witness instances in a common world and preserve case order.
openPairTransport ::
    foreach
        (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (d :: Nat) (pair :: Nat) (payload :: Expr)
        (q1 :: Ty) (proof1 :: Expr) (a1 :: Ty) (lhs1 :: Ty) (rhs1 :: Ty)
        (q2 :: Ty) (proof2 :: Expr) (a2 :: Ty) (lhs2 :: Ty) (rhs2 :: Ty) ->
    WfSig sig ->
    World sig WkId g g ->
    Lookup sig d NominalEqualityDecl ->
    PointwiseWitnessAt sig rt g d proof1 a1 lhs1 rhs1 ->
    PointwiseWitnessAt sig rt g d proof2 a2 lhs2 rhs2 ->
    HasType sig g (PairCases pair payload q1 proof1 lhs1 rhs1 q2 proof2 lhs2 rhs2) (tConApp pair [rhs1, rhs2]) ->
    OpenPairTransport sig g (PairCases pair payload q1 proof1 lhs1 rhs1 q2 proof2 lhs2 rhs2) pair payload lhs1 rhs1 lhs2 rhs2
openPairTransport sig rt g d pair payload q1 proof1 a1 lhs1 rhs1 q2 proof2 a2 lhs2 rhs2 ws wd decl (PointwiseWitnessAt typed1 red1) (PointwiseWitnessAt typed2 red2) typedCase =
    let out = tConApp pair [rhs1, rhs2]
        inner =
            ECase (shiftTy Zero q2) (shiftE Zero proof2) (shiftTy Zero out)
                [ ECoLam (shiftTy Zero rhs2) (shiftTy Zero lhs2)
                    (ECastR (shiftE (Succ Zero) (shiftE Zero payload)) (RCoSub (CoCon pair [CoSym (CoVar (Succ Zero)), CoSym (CoVar Zero)])))
                ]
        nc = worldNoCoer wd
     in case matchAtTarget sig rt g d q1 proof1 out a1 lhs1 rhs1 inner ws nc decl typed1 typedCase red1 of
            OpenPointwiseNeutral n ne trace typed -> PairFirstNeutral n ne trace typed
            OpenPointwiseSelected co1 evidence1 prefix typedInner ->
                case firstSlot pair payload q2 proof2 out lhs2 rhs2 co1 of
                    Refl ->
                        let arm = ECastR (shiftE Zero payload) (RCoSub (CoCon pair [CoSym (shiftCo Zero co1), CoSym (CoVar Zero)]))
                         in case matchAtTarget sig rt g d q2 proof2 out a2 lhs2 rhs2 arm ws nc decl typed2 typedInner red2 of
                                OpenPointwiseNeutral n ne suffix typed -> PairSecondNeutral co1 n evidence1 ne (starTrans prefix suffix) typed
                                OpenPointwiseSelected co2 evidence2 suffix typed -> case secondSlot pair payload co1 co2 of
                                    Refl -> PairTransported co1 co2 evidence1 evidence2 (starTrans prefix suffix) typed
