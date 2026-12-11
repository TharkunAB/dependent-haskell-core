{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Closed and open reducibility of one structural fixed-point application.
module DHCore.Dep.Logical.FixDataApplication (
    ClosedCall (..),
    OpenCall (..),
    ClosedCase,
    OpenCase,
    CaseBeta,
    reduceDataCall,
    reduceDataCallO,
) where

import DHCore.Dep.Context (NoCoer)
import DHCore.Dep.Logical.FixDataForce (CastIH (..), ForcedFields, inductTypedData, inductTypedDataO)
import DHCore.Dep.Logical.FixDataInduction (DirectIH)
import DHCore.Dep.Logical.FixDataSteps (argsSteps, bindArg (..), reflectStructuralCase)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt, dataFixAlts (..))
import DHCore.Dep.Logical.NbE (InterpFields, MuData, Red0, SubList (..), red0Expand)
import DHCore.Dep.Logical.Neutral (NeReach)
import qualified DHCore.Dep.Logical.Open.Relation as O
import DHCore.Dep.Logical.Open.Steps (CastStack (..), preserveNcs)
import DHCore.Dep.Logical.Skeleton (PosCode, SkelTy)
import DHCore.Dep.Logical.SubAction (actEAt (..), actEsAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtCase, actEAtVarZero)
import DHCore.Dep.Sig (Is (..), Lookup, RoleTable, Sig)
import DHCore.Dep.Syntax (Expr (..), RArg, SlotTag, Ty (..), tConApp (..))
import DHCore.Dep.Typing (Entry, HasType (..), NonCastSteps, WfSig)
import Data.Kind (Type)
import Data.List.Dependent.All (All2)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The active data case after unfolding and applying the leading lambda.
type ActiveCall w f q r alts = actEAt Zero Zero (bindArg w (bindArg f SLNil)) (ECase q (EVar Zero) r (dataFixAlts Zero alts))

-- | One beta step exposes the active case under its two substitutions.
type CaseBeta sig g f lam q r alts =
    foreach (w :: Expr) -> NonCastSteps sig g (EApp lam w) (ActiveCall w f q r alts)

-- | A recursive result in the closed model, before and after unfolding.
type ClosedCall :: Sig -> RoleTable -> SkelTy -> Expr -> Expr -> Expr -> Type
data ClosedCall sig rt sk f lam e where
    ClosedCall :: Red0 sig rt sk (EApp f e) -> Red0 sig rt sk (EApp lam e) -> ClosedCall sig rt sk f lam e

-- | A recursive result at an open world, before and after unfolding.
type OpenCall :: Sig -> RoleTable -> SkelTy -> List Entry -> Expr -> Expr -> Expr -> Type
data OpenCall sig rt sk g f lam e where
    OpenCall :: O.Red0O sig rt sk g (EApp f e) -> O.Red0O sig rt sk g (EApp lam e) -> OpenCall sig rt sk g f lam e

-- | The selected closed branch is reducible under its field hypotheses.
type ClosedCase sig rt sk d args env codes f lam q r alts res =
    forall v.
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    InterpFields sig env (MuData sig rt d env codes) cs es ->
    All2 (DirectIH (CastIH sig [] (tConApp d args) (ClosedCall sig rt sk f lam))) cs es ->
    Is v ->
    HasType sig [] v (tConApp d args) ->
    ForcedFields sig [] d v j ord es ->
    MuData sig rt d env codes v ->
    HasType sig [] (ActiveCall v f q r alts) res ->
    Red0 sig rt sk (ActiveCall v f q r alts)

-- | The selected open branch is reducible under its field hypotheses.
type OpenCase sig rt sk g d args env codes f lam q r alts res =
    forall v.
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    O.InterpFieldsO sig env (O.MuDataO sig rt d env codes) cs g es ->
    All2 (DirectIH (CastIH sig g (tConApp d args) (OpenCall sig rt sk g f lam))) cs es ->
    Is v ->
    HasType sig g v (tConApp d args) ->
    ForcedFields sig g d v j ord es ->
    O.MuDataO sig rt d env codes g v ->
    HasType sig g (ActiveCall v f q r alts) res ->
    O.Red0O sig rt sk g (ActiveCall v f q r alts)

-- | Induct on the fields of the typed closed scrutinee.
reduceDataCall ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (args :: List Ty) (sk :: SkelTy) (f :: Expr) (lam :: Expr) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (w :: Expr) ->
    WfSig sig ->
    NonCastSteps sig [] f lam ->
    CaseBeta sig [] f lam q r alts ->
    HasType sig [] lam (TArr tm mf mp (tConApp d args) res) ->
    HasType sig [] w (tConApp d args) ->
    ClosedCase sig rt sk d args env codes f lam q r alts res ->
    MuData sig rt d env codes w ->
    ClosedCall sig rt sk f lam w
reduceDataCall sig rt d args sk f lam q r alts w ws unfold beta dl dw con input =
    case inductTypedData sig d args ws (closedCtorCase sig rt args sk f lam q r alts ws unfold beta dl con) input of
        CastIH run -> run (Is w) (Is CSNone) dw

-- | A constructor reaches the logical branch after beta reduction.
closedCtorCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (args :: List Ty) (sk :: SkelTy) (f :: Expr) (lam :: Expr) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    WfSig sig ->
    NonCastSteps sig [] f lam ->
    CaseBeta sig [] f lam q r alts ->
    HasType sig [] lam (TArr tm mf mp (tConApp d args) res) ->
    ClosedCase sig rt sk d args env codes f lam q r alts res ->
    forall v.
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    InterpFields sig env (MuData sig rt d env codes) cs es ->
    All2 (DirectIH (CastIH sig [] (tConApp d args) (ClosedCall sig rt sk f lam))) cs es ->
    Is v ->
    HasType sig [] v (tConApp d args) ->
    ForcedFields sig [] d v j ord es ->
    MuData sig rt d env codes v ->
    ClosedCall sig rt sk f lam v
closedCtorCase sig rt _ sk f lam q r alts ws unfold beta dl con j ts ord xs kos es cs pos ifs ihs (Is v) dv forced related =
    let st = beta v
        sl = bindArg v (bindArg f SLNil)
        dc = preserveNcs sig [] ws (EApp lam v) (actEAt Zero Zero sl (ECase q (EVar Zero) r (dataFixAlts Zero alts))) (TyApp dl dv) st
        rc = con j ts ord xs kos es cs pos ifs ihs (Is v) dv forced related dc
        out = red0Expand sig rt sk st rc
     in ClosedCall (red0Expand sig rt sk (argsSteps [v] unfold) out) out

-- | Induct on the fields of an open scrutinee, reflecting a neutral scrutinee.
reduceDataCallO ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (d :: Nat) (args :: List Ty) (sk :: SkelTy) (f :: Expr) (lam :: Expr) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (w :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    NonCastSteps sig g f lam ->
    CaseBeta sig g f lam q r alts ->
    HasType sig g lam (TArr tm mf mp (tConApp d args) res) ->
    HasType sig g w (tConApp d args) ->
    OpenCase sig rt sk g d args env codes f lam q r alts res ->
    O.MuDataO sig rt d env codes g w ->
    OpenCall sig rt sk g f lam w
reduceDataCallO sig rt g d args sk f lam q r alts w ws nc unfold beta dl dw con input =
    case inductTypedDataO sig g d args ws nc (openCtorCase sig rt g args sk f lam q r alts ws unfold beta dl con) (openNeutralCase sig rt sk f lam q r alts unfold beta) input of
        CastIH run -> run (Is w) (Is CSNone) dw

-- | A constructor in an open world reaches the logical branch.
openCtorCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (args :: List Ty) (sk :: SkelTy) (f :: Expr) (lam :: Expr) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    WfSig sig ->
    NonCastSteps sig g f lam ->
    CaseBeta sig g f lam q r alts ->
    HasType sig g lam (TArr tm mf mp (tConApp d args) res) ->
    OpenCase sig rt sk g d args env codes f lam q r alts res ->
    forall v.
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    O.InterpFieldsO sig env (O.MuDataO sig rt d env codes) cs g es ->
    All2 (DirectIH (CastIH sig g (tConApp d args) (OpenCall sig rt sk g f lam))) cs es ->
    Is v ->
    HasType sig g v (tConApp d args) ->
    ForcedFields sig g d v j ord es ->
    O.MuDataO sig rt d env codes g v ->
    OpenCall sig rt sk g f lam v
openCtorCase sig rt g _ sk f lam q r alts ws unfold beta dl con j ts ord xs kos es cs pos ifs ihs (Is v) dv forced related =
    let st = beta v
        sl = bindArg v (bindArg f SLNil)
        dc = preserveNcs sig g ws (EApp lam v) (actEAt Zero Zero sl (ECase q (EVar Zero) r (dataFixAlts Zero alts))) (TyApp dl dv) st
        rc = con j ts ord xs kos es cs pos ifs ihs (Is v) dv forced related dc
        out = O.red0Expand sig rt sk st rc
     in OpenCall (O.red0Expand sig rt sk (argsSteps [v] unfold) out) out

-- | A neutral scrutinee has no branch and no recursive call.
openNeutralCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (sk :: SkelTy) (f :: Expr) (lam :: Expr) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    NonCastSteps sig g f lam ->
    CaseBeta sig g f lam q r alts ->
    Is v ->
    HasType sig g v a ->
    NeReach sig g v ->
    OpenCall sig rt sk g f lam v
openNeutralCase sig rt sk f _ q r alts unfold beta (Is v) _ neutral =
    let sl = bindArg v (bindArg f SLNil)
        aes = dataFixAlts Zero alts
     in case actEAtCase Zero Zero sl q (EVar Zero) r aes of
            Refl -> case actEAtVarZero Zero Zero (bindArg f SLNil) of
                Refl ->
                    let rc = reflectStructuralCase sig rt sk (actTyAt Zero Zero sl q) (actTyAt Zero Zero sl r) (actEsAt Zero Zero sl aes) neutral
                        out = O.red0Expand sig rt sk (beta v) rc
                     in OpenCall (O.red0Expand sig rt sk (argsSteps [v] unfold) out) out
