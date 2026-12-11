{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Select one nominal pointwise equation under a semantic substitution.
module DHCore.Dep.FunExt.PointwiseOpen (
    OpenPointwiseMatch (..),
    matchAtTarget,
    openPointwiseMatch,
    retainedSub,
    closedRetainedPointwiseMatch,
) where

import DHCore.Dep.Context (NoCoer (..))
import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.FunExt.PointwiseNominal (NominalEqualityDecl, PointwiseMatch (..))
import DHCore.Dep.Logical.NbE (DummyK, LogicalTypeHit (..), SubList (..), lenEntries (..), skel0ConAppEq, tConAppInj)
import DHCore.Dep.Logical.Neutral (Ne (NeCase), NeReach (..))
import DHCore.Dep.Logical.Open.Canonical (neClosed)
import DHCore.Dep.Logical.Open.Elim (allCastClosedRed0)
import DHCore.Dep.Logical.Open.FundData (BareMuDataO (..), muDataBareAtConAppO)
import DHCore.Dep.Logical.Open.Fundamental (fundamentalO)
import DHCore.Dep.Logical.Open.Relation (Red0O, World, worldId, worldNoCoer)
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk)
import DHCore.Dep.Logical.Open.Steps (ncsToSteps, preserveSteps, stepsCaseScrut)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), declBases (..), instOpenSkels (..), keepParamList (..), lenSig (..), skel0 (..), skelUsWith (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtApp, actEAtCase, actEAtCoLam, actEsAtCons, actEsAtNil, actTyAtConApp, actTysAtCons, actTysAtNil)
import DHCore.Dep.Logical.SubstCompose (hasTypeSubstList)
import DHCore.Dep.Logical.Typing (Level (L0), LogicalHasType, LogicalKind, LogicalWfCtx (..), LogicalWfSig (..), logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (WkId))
import DHCore.Dep.Roles (LeastRoles)
import DHCore.Dep.Sig
import DHCore.Dep.Step (Step (SCase, SCoBeta), StepsTo)
import DHCore.Dep.Subst (Hit (HitRet))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (CoHas, Entry (ERet), HasType (TyCon), SlotsOk (SlotsEq, SlotsNil), WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (absurd)
import GHC.List (List)

{- | In an open target, the scrutinee can stay neutral. A constructor selects
an actual coercion and enters its typed branch.
-}
type OpenPointwiseMatch :: Sig -> List Entry -> Ty -> Expr -> Ty -> Ty -> Ty -> Expr -> Type
data OpenPointwiseMatch sig g q proof out lhs rhs arm where
    OpenPointwiseNeutral ::
        foreach (n :: Expr) ->
        Ne sig g n ->
        StepsTo sig g (ECase q proof out [ECoLam rhs lhs arm]) n ->
        HasType sig g n out ->
        OpenPointwiseMatch sig g q proof out lhs rhs arm
    OpenPointwiseSelected ::
        foreach (co :: Co) ->
        CoHas sig g co rhs lhs ->
        StepsTo sig g (ECase q proof out [ECoLam rhs lhs arm]) (substE Zero (coerRepl co) arm) ->
        HasType sig g (substE Zero (coerRepl co) arm) out ->
        OpenPointwiseMatch sig g q proof out lhs rhs arm

-- | Carry out the match using a semantic result and the substituted case typing.
matchAtTarget ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (d :: Nat) (q :: Ty) (proof :: Expr) (out :: Ty) (a :: Ty) (lhs :: Ty) (rhs :: Ty) (arm :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    Lookup sig d NominalEqualityDecl ->
    HasType sig g proof (tConApp d [a, lhs, rhs]) ->
    HasType sig g (ECase q proof out [ECoLam rhs lhs arm]) out ->
    Red0O sig rt (skel0 sig rt (tConApp d [a, lhs, rhs])) g proof ->
    OpenPointwiseMatch sig g q proof out lhs rhs arm
matchAtTarget sig rt g d q proof out a lhs rhs arm ws nc decl typedProof typedCase red =
    case skel0ConAppEq sig rt d [a, lhs, rhs] decl of
        Refl ->
            case muDataBareAtConAppO
                sig
                rt
                g
                d
                [a, lhs, rhs]
                proof
                ws
                nc
                (allCastClosedRed0 sig rt (instOpenSkels (keepParamList [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))] (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys [a, lhs, rhs]))) (declBases sig rt d)) g)
                typedProof
                red of
                BareMuNe (NeReach n steps ne) ->
                    let trace = ncsToSteps (stepsCaseScrut steps)
                     in OpenPointwiseNeutral
                            (ECase q n out [ECoLam rhs lhs arm])
                            (NeCase ne)
                            trace
                            (preserveSteps sig g ws (ECase q proof out [ECoLam rhs lhs arm]) (ECase q n out [ECoLam rhs lhs arm]) typedCase trace)
                BareMuDataO i ts' ord xs kos es _ _ steps ready _ ->
                    case preserveSteps sig g ws proof (ECon d i ts' ord xs kos es) typedProof steps of
                        TyCon ld lcon _ slots -> case lookupAlgUnique (lookupAlgInd decl) ld of
                            AlgEq Refl Refl -> case tConAppInj d ts' [a, lhs, rhs] Refl of
                                Refl -> case lcon of
                                    LHere -> case slots of
                                        SlotsEq evidence SlotsNil -> case kos of
                                            one : _ -> case one of
                                                RANom co ->
                                                    let trace = starTrans (ncsToSteps (stepsCaseScrut steps)) (StarStep (SCase ready LHere) (StarStep SCoBeta StarRefl))
                                                     in OpenPointwiseSelected
                                                            co
                                                            evidence
                                                            trace
                                                            (preserveSteps sig g ws (ECase q proof out [ECoLam rhs lhs arm]) (substE Zero (coerRepl co) arm) typedCase trace)
                                    LThere absent -> case absent of {}

{- | Substitute the open witness and the case. The arm is substituted one
binder deeper, so its local nominal slot stays bound.
-}
openPointwiseMatch ::
    foreach
        (sig :: Sig)
        (rt :: RoleTable)
        (gt :: List Entry)
        (g :: List Entry)
        (sl :: SubList)
        (d :: Nat)
        (q :: Ty)
        (proof :: Expr)
        (out :: Ty)
        (a :: Ty)
        (lhs :: Ty)
        (rhs :: Ty)
        (arm :: Expr) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    Lookup sig d NominalEqualityDecl ->
    LogicalHasType sig g L0 proof (tConApp d [a, lhs, rhs]) ->
    HasType sig g (ECase q proof out [ECoLam rhs lhs arm]) out ->
    OpenPointwiseMatch
        sig
        gt
        (actTyAt (lenEntries gt) Zero sl q)
        (actEAt (lenEntries gt) Zero sl proof)
        (actTyAt (lenEntries gt) Zero sl out)
        (actTyAt (lenEntries gt) Zero sl lhs)
        (actTyAt (lenEntries gt) Zero sl rhs)
        (actEAt (lenEntries gt) (Succ Zero) sl arm)
openPointwiseMatch sig rt gt g sl d q proof out a lhs rhs arm ws ls lr wd ss decl typedProof typedCase =
    let n = lenEntries gt
        ts = [a, lhs, rhs]
        alt = ECoLam rhs lhs arm
        sub = semSubToSubOk ss
     in case actTyAtConApp n Zero sl d ts of
            Refl -> case actTysAtCons n Zero sl a [lhs, rhs] of
                Refl -> case actTysAtCons n Zero sl lhs [rhs] of
                    Refl -> case actTysAtCons n Zero sl rhs [] of
                        Refl -> case actTysAtNil n Zero sl of
                            Refl -> case actEAtCase n Zero sl q proof out [alt] of
                                Refl -> case actEsAtCons n Zero sl alt [] of
                                    Refl -> case actEsAtNil n Zero sl of
                                        Refl -> case actEAtCoLam n Zero sl rhs lhs arm of
                                            Refl ->
                                                matchAtTarget
                                                    sig
                                                    rt
                                                    gt
                                                    d
                                                    (actTyAt n Zero sl q)
                                                    (actEAt n Zero sl proof)
                                                    (actTyAt n Zero sl out)
                                                    (actTyAt n Zero sl a)
                                                    (actTyAt n Zero sl lhs)
                                                    (actTyAt n Zero sl rhs)
                                                    (actEAt n (Succ Zero) sl arm)
                                                    ws
                                                    (worldNoCoer wd)
                                                    decl
                                                    (hasTypeSubstList sig gt g sl [] proof sub (logicalToHasType sig typedProof))
                                                    (hasTypeSubstList sig gt g sl [] (ECase q proof out [alt]) sub typedCase)
                                                    (fundamentalO sig rt ws ls lr gt g sl L0 proof (tConApp d ts) wd ss typedProof)

-- | The semantic substitution for one retained argument.
type RetainedInstance x = SLCons DummyK x SLNil

-- | The checked closing substitution for a retained ground operand.
retainedSub ::
    foreach (sig :: Sig) (rt :: RoleTable) (b :: Nat) (x :: Expr) ->
    LogicalKind sig [] L0 (TCon b) KType ->
    HasType sig [] x (TCon b) ->
    Red0O sig rt (skel0 sig rt (TCon b)) [] x ->
    SemSub sig rt [] (RetainedInstance x) [ERet (TCon b)]
retainedSub _ _ _ x ka typed red =
    SSCons SSNil (SemHitO (HitRet (Is x) typed) LTHRet (SPRet ka red))

{- | Close one retained index with an independently checked logical operand.
The result is the existing selected match, so its observations follow from
the same closed nominal completeness theorem.
-}
closedRetainedPointwiseMatch ::
    foreach (sig :: Sig) (b :: Nat) (d :: Nat) (q :: Ty) (f :: Expr) (out :: Ty) (lhs :: Ty) (rhs :: Ty) (arm :: Expr) (x :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d NominalEqualityDecl ->
    LogicalKind sig [] L0 (TCon b) KType ->
    LogicalHasType sig [] L0 x (TCon b) ->
    LogicalHasType sig [ERet (TCon b)] L0 (EApp f (EVar Zero)) (tConApp d [TCon b, lhs, rhs]) ->
    HasType sig [ERet (TCon b)] (ECase q (EApp f (EVar Zero)) out [ECoLam rhs lhs arm]) out ->
    PointwiseMatch
        sig
        (actTyAt Zero Zero (RetainedInstance x) q)
        (actEAt Zero Zero (RetainedInstance x) f)
        x
        (actTyAt Zero Zero (RetainedInstance x) out)
        (actTyAt Zero Zero (RetainedInstance x) lhs)
        (actTyAt Zero Zero (RetainedInstance x) rhs)
        (actEAt Zero (Succ Zero) (RetainedInstance x) arm)
closedRetainedPointwiseMatch sig b d q f out lhs rhs arm x (MkLogicalWfSig rt ws ls lr) decl ka argument typedProof typedCase =
    let wd = worldId LWCNil NTVNil NCNil
        argRed = fundamentalO sig rt ws ls lr [] [] SLNil L0 x (TCon b) wd SSNil argument
        ss = retainedSub sig rt b x ka (logicalToHasType sig argument) argRed
     in case actEAtApp Zero Zero (SLCons (RANom (CoRefl unitBody)) x SLNil) f (EVar Zero) of
            Refl -> case openPointwiseMatch sig rt [] [ERet (TCon b)] (SLCons (RANom (CoRefl unitBody)) x SLNil) d q (EApp f (EVar Zero)) out (TCon b) lhs rhs arm ws ls lr wd ss decl typedProof typedCase of
                OpenPointwiseNeutral _ ne _ _ -> absurd (neClosed ne)
                OpenPointwiseSelected co evidence trace typedArm -> PointwiseMatch co evidence trace typedArm
