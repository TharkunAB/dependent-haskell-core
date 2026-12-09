{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Closed canonicity from the open fundamental theorem. See Note [Closed
canonicity from the open theorem].
-}
module DHCore.Dep.Logical.Open.Canonical (
    neClosed,
    fieldsStuckClosed,
    red0ConAppClosed,
    logicalCanonicalDataO,
) where

import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.Logical.NbE (CanonicalData (..), SubList (..), skel0ConAppEq, tConAppAbsurd (..), tConAppInj)
import DHCore.Dep.Logical.Neutral (FieldsStuck (..), Ne (..), NeReach (..))
import DHCore.Dep.Logical.Open.Elim (allCastClosedRed0, reflect0)
import DHCore.Dep.Logical.Open.FundData (BareMuDataO (..), muDataBareAtConAppO)
import DHCore.Dep.Logical.Open.Fundamental (fundamentalO)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemSub (..))
import DHCore.Dep.Logical.Open.Steps (preserveSteps)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), declBases (..), instOpenSkels (..), keepParamList (..), lenSig (..), skel0 (..), skelUsWith (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalWfCtx (..), LogicalWfSig (..), logicalToHasType)
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void, absurd)
import GHC.List (List)

{- Note [Closed canonicity from the open theorem]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
At the empty context, 'fundamentalO' with the empty semantic substitution
'SSNil' gives the open relation at the term itself. The action of 'SLNil'
at length zero is the identity by computation, so no identity equation is
necessary ('red0ConAppClosed').

At a datatype type @tConApp d ts@, the relation is 'MuDataO'
('skel0ConAppEq'). 'MuNe' does not occur at the empty context: a neutral
term has a variable at its head ('NeVar'), so 'Ne' is empty there
('neClosed'). 'muDataBareAtConAppO' then gives a constructor with ready
fields, because a value that ends in a cast does not have a datatype type.

'logicalCanonicalDataO' has the result type 'CanonicalData' of the closed
lemma 'DHCore.Dep.Logical.NbE.logicalCanonicalData'. So the two statements
are the same. The closed lemma comes from the closed fundamental theorem.
This one comes from 'fundamentalO'.
-}

-- | A neutral term needs a variable, so there is no neutral term at the empty context. See Note [Closed canonicity from the open theorem].
neClosed :: Ne sig [] n -> Void
neClosed (NeVar l) = case l of {}
neClosed (NeApp ne) = neClosed ne
neClosed (NeTApp ne) = neClosed ne
neClosed (NeCoApp ne) = neClosed ne
neClosed (NeCoAppR ne) = neClosed ne
neClosed (NeCase ne) = neClosed ne
neClosed (NeCaseR ne) = neClosed ne
neClosed (NeCaseMatch ne) = neClosed ne
neClosed (NeCaseLit ne) = neClosed ne
neClosed (NeCast _ ne) = neClosed ne
neClosed (NeCastR _ ne) = neClosed ne
neClosed (NeConField fs) = fieldsStuckClosed fs

-- | No constructor is stuck at the empty context. See Note [Closed canonicity from the open theorem].
fieldsStuckClosed :: FieldsStuck sig [] ord es -> Void
fieldsStuckClosed (StuckHere ne) = neClosed ne
fieldsStuckClosed (StuckPastPrim fs) = fieldsStuckClosed fs
fieldsStuckClosed (StuckPastLazy _ fs) = fieldsStuckClosed fs
fieldsStuckClosed (StuckPastErased _ fs) = fieldsStuckClosed fs

-- | The open relation at a closed term of a datatype type, at either level. See Note [Closed canonicity from the open theorem].
red0ConAppClosed ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (d :: Nat) (ts :: List Ty) (lvl :: Level) (e :: Expr) ->
    LogicalHasType sig [] lvl e (tConApp d ts) ->
    Red0O sig rt (skel0 sig rt (tConApp d ts)) [] e
red0ConAppClosed sig rt ws ls lr d ts lvl e de = case lvl of
    L0 -> fundamentalO sig rt ws ls lr [] [] SLNil L0 e (tConApp d ts) (worldId LWCNil NTVNil NCNil) SSNil de
    L1 -> case fundamentalO sig rt ws ls lr [] [] SLNil L1 e (tConApp d ts) (worldId LWCNil NTVNil NCNil) SSNil de of
        R1Base _ r0 -> r0
        R1Ne nv -> reflect0 sig rt (skel0 sig rt (tConApp d ts)) nv
        R1AllType{} -> tConAppAbsurd d ts Refl
        R1AllIdx{} -> tConAppAbsurd d ts Refl
        R1Arr{} -> tConAppAbsurd d ts Refl
        R1Pi{} -> tConAppAbsurd d ts Refl
        R1CoArr{} -> tConAppAbsurd d ts Refl
        R1CoArrR{} -> tConAppAbsurd d ts Refl

-- | A closed logical term of a datatype type reduces to a constructor with ready fields. See Note [Closed canonicity from the open theorem].
logicalCanonicalDataO ::
    foreach (sig :: Sig) (d :: Nat) (ks :: List Kind) (cs :: List Con) (ts :: List Ty) (lvl :: Level) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalHasType sig [] lvl e (tConApp d ts) ->
    CanonicalData sig d cs ts e
logicalCanonicalDataO sig d ks _ ts lvl e (MkLogicalWfSig rt ws ls lr) ld de =
    case skel0ConAppEq sig rt d ts ld of
        Refl ->
            case muDataBareAtConAppO
                sig
                rt
                []
                d
                ts
                e
                ws
                NCNil
                (allCastClosedRed0 sig rt (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts))) (declBases sig rt d)) [])
                (logicalToHasType sig de)
                (red0ConAppClosed sig rt ws ls lr d ts lvl e de) of
                BareMuNe (NeReach _ _ ne) -> absurd (neClosed ne)
                BareMuDataO j ts2 ord xs kos es _ _ st rdy _ ->
                    case preserveSteps sig [] ws e (ECon d j ts2 ord xs kos es) (logicalToHasType sig de) st of
                        TyCon ld' lcon _ _ -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                            AlgEq Refl Refl -> case tConAppInj d ts2 ts Refl of
                                Refl -> CanonicalData j xs kos es lcon st rdy
