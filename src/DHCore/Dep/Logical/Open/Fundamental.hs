{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The open fundamental theorem of Slice 13b-3 (step 13b-3e): the
dispatcher 'fundamentalO' and the functions on the list judgments that
are mutually recursive with it. See Note [The open fundamental theorem]
in "DHCore.Dep.Logical.Open.FundBase" and Note [Pending cases].
-}
module DHCore.Dep.Logical.Open.Fundamental (
    PendBind,
    PendOne,
    PendTwo,
    PendThree,
    PendLet,
    PendCaseLit,
    PendCase,
    PendCaseR,
    PendCon,
    FundPending (..),
    fundamentalO,
    fundAltsO,
    fundAltsRO,
    fundSlotsO,
    fundLitsO,
) where

import DHCore.Dep.Context
import DHCore.Dep.Logical.NbE (SubList (..), isLevel)
import DHCore.Dep.Logical.Open.FundBase (AltsIH (..), AltsRIH (..), FundIH, FundRes, LitIH (..), SlotsIH (..))
import DHCore.Dep.Logical.Open.FundLeaf
import DHCore.Dep.Logical.Open.FundTerm (fundAppO, fundLamO)
import DHCore.Dep.Logical.Open.Relation (World (..))
import DHCore.Dep.Logical.Open.SemSub (SemSub (..))
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Typing (Level (..), LogicalAltsOk (..), LogicalAltsROk (..), LogicalHasType (..), LogicalLitBranches (..), LogicalSlotsOk (..), logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..))
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [Pending cases]
~~~~~~~~~~~~~~~~~~~~~~~
Step 13b-3e adds the case lemmas of 'fundamentalO' in several commits.
'fundamentalO' has its final form from the first commit, so that the
totality checker checks the recursion through the induction hypotheses
and the list judgments early. A case that has no lemma yet calls a
field of 'FundPending'. The field takes the derivation and the results
that the final lemma takes. Each field type fits all the rules with the
same form of premises: 'PendBind' fits each rule with one premise under
a binder, for example. When the last rule of a form has its lemma, its
field goes. When no field remains, 'FundPending' goes.
-}

-- | A rule with one premise under a binder. See Note [Pending cases].
type PendBind :: Sig -> RoleTable -> Type
type PendBind sig rt =
    forall (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) (en :: Entry) (lvl1 :: Level) (e1 :: Expr) (a1 :: Ty).
    foreach (gt :: List Entry) (sl :: SubList) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    LogicalHasType sig (en : g) lvl1 e1 a1 ->
    FundIH sig rt (en : g) lvl1 e1 a1 ->
    FundRes sig rt gt sl lvl e a

-- | A rule with one premise. See Note [Pending cases].
type PendOne :: Sig -> RoleTable -> Type
type PendOne sig rt =
    forall (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) (lvl1 :: Level) (e1 :: Expr) (a1 :: Ty).
    foreach (gt :: List Entry) (sl :: SubList) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    LogicalHasType sig g lvl1 e1 a1 ->
    FundRes sig rt gt sl lvl1 e1 a1 ->
    FundRes sig rt gt sl lvl e a

-- | A rule with two premises. See Note [Pending cases].
type PendTwo :: Sig -> RoleTable -> Type
type PendTwo sig rt =
    forall (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) (lvl1 :: Level) (e1 :: Expr) (a1 :: Ty) (lvl2 :: Level) (e2 :: Expr) (a2 :: Ty).
    foreach (gt :: List Entry) (sl :: SubList) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    LogicalHasType sig g lvl1 e1 a1 ->
    LogicalHasType sig g lvl2 e2 a2 ->
    FundRes sig rt gt sl lvl1 e1 a1 ->
    FundRes sig rt gt sl lvl2 e2 a2 ->
    FundRes sig rt gt sl lvl e a

-- | A rule with three premises. See Note [Pending cases].
type PendThree :: Sig -> RoleTable -> Type
type PendThree sig rt =
    forall (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) (lvl1 :: Level) (e1 :: Expr) (a1 :: Ty) (lvl2 :: Level) (e2 :: Expr) (a2 :: Ty) (lvl3 :: Level) (e3 :: Expr) (a3 :: Ty).
    foreach (gt :: List Entry) (sl :: SubList) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    LogicalHasType sig g lvl1 e1 a1 ->
    LogicalHasType sig g lvl2 e2 a2 ->
    LogicalHasType sig g lvl3 e3 a3 ->
    FundRes sig rt gt sl lvl1 e1 a1 ->
    FundRes sig rt gt sl lvl2 e2 a2 ->
    FundRes sig rt gt sl lvl3 e3 a3 ->
    FundRes sig rt gt sl lvl e a

-- | A rule with one premise and one premise under a binder ('LTyLet'). See Note [Pending cases].
type PendLet :: Sig -> RoleTable -> Type
type PendLet sig rt =
    forall (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) (lvl1 :: Level) (e1 :: Expr) (a1 :: Ty) (en :: Entry) (lvl2 :: Level) (e2 :: Expr) (a2 :: Ty).
    foreach (gt :: List Entry) (sl :: SubList) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    LogicalHasType sig g lvl1 e1 a1 ->
    LogicalHasType sig (en : g) lvl2 e2 a2 ->
    FundRes sig rt gt sl lvl1 e1 a1 ->
    FundIH sig rt (en : g) lvl2 e2 a2 ->
    FundRes sig rt gt sl lvl e a

-- | 'LTyCaseLit': the scrutinee, the default branch and the literal branches under a binder. See Note [Pending cases].
type PendCaseLit :: Sig -> RoleTable -> Type
type PendCaseLit sig rt =
    forall (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) (e1 :: Expr) (a1 :: Ty) (en :: Entry) (e2 :: Expr) (t :: Ty) (ks :: List PrimLit) (es :: List Expr).
    foreach (gt :: List Entry) (sl :: SubList) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    LogicalHasType sig g L0 e1 a1 ->
    LogicalHasType sig (en : g) lvl e2 t ->
    FundRes sig rt gt sl L0 e1 a1 ->
    FundIH sig rt (en : g) lvl e2 t ->
    ( foreach (gt1 :: List Entry) (sl1 :: SubList) ->
      World sig WkId gt1 gt1 ->
      SemSub sig rt gt1 sl1 (en : g) ->
      LitIH sig rt gt1 sl1 (en : g) lvl ks es t
    ) ->
    FundRes sig rt gt sl lvl e a

-- | 'LTyCase': the scrutinee and the alternatives. See Note [Pending cases].
type PendCase :: Sig -> RoleTable -> Type
type PendCase sig rt =
    forall (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) (e1 :: Expr) (a1 :: Ty) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty).
    foreach (gt :: List Entry) (sl :: SubList) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    LogicalHasType sig g L0 e1 a1 ->
    FundRes sig rt gt sl L0 e1 a1 ->
    AltsIH sig rt gt sl g q alts cs ts r ->
    FundRes sig rt gt sl lvl e a

-- | 'LTyCaseR': the scrutinee and the alternatives. See Note [Pending cases].
type PendCaseR :: Sig -> RoleTable -> Type
type PendCaseR sig rt =
    forall (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) (e1 :: Expr) (a1 :: Ty) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty).
    foreach (gt :: List Entry) (sl :: SubList) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    LogicalHasType sig g L0 e1 a1 ->
    FundRes sig rt gt sl L0 e1 a1 ->
    AltsRIH sig rt gt sl g q alts cs ts i d j r ->
    FundRes sig rt gt sl lvl e a

-- | 'LTyCon': the slots. See Note [Pending cases].
type PendCon :: Sig -> RoleTable -> Type
type PendCon sig rt =
    forall (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg).
    foreach (gt :: List Entry) (sl :: SubList) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    SlotsIH sig rt gt sl g slots xs kos es env ->
    FundRes sig rt gt sl lvl e a

-- | The cases of 'fundamentalO' that have no lemma yet. See Note [Pending cases].
type FundPending :: Sig -> RoleTable -> Type
data FundPending sig rt where
    FundPending ::
        PendBind sig rt ->
        PendOne sig rt ->
        PendTwo sig rt ->
        PendThree sig rt ->
        PendLet sig rt ->
        PendCaseLit sig rt ->
        PendCase sig rt ->
        PendCaseR sig rt ->
        PendCon sig rt ->
        FundPending sig rt

pendBind :: FundPending sig rt -> PendBind sig rt
pendBind (FundPending p _ _ _ _ _ _ _ _) = p

pendOne :: FundPending sig rt -> PendOne sig rt
pendOne (FundPending _ p _ _ _ _ _ _ _) = p

pendTwo :: FundPending sig rt -> PendTwo sig rt
pendTwo (FundPending _ _ p _ _ _ _ _ _) = p

pendThree :: FundPending sig rt -> PendThree sig rt
pendThree (FundPending _ _ _ p _ _ _ _ _) = p

pendLet :: FundPending sig rt -> PendLet sig rt
pendLet (FundPending _ _ _ _ p _ _ _ _) = p

pendCaseLit :: FundPending sig rt -> PendCaseLit sig rt
pendCaseLit (FundPending _ _ _ _ _ p _ _ _) = p

pendCase :: FundPending sig rt -> PendCase sig rt
pendCase (FundPending _ _ _ _ _ _ p _ _) = p

pendCaseR :: FundPending sig rt -> PendCaseR sig rt
pendCaseR (FundPending _ _ _ _ _ _ _ p _) = p

pendCon :: FundPending sig rt -> PendCon sig rt
pendCon (FundPending _ _ _ _ _ _ _ _ p) = p

-- | The open fundamental theorem. See Note [The open fundamental theorem] in "DHCore.Dep.Logical.Open.FundBase".
fundamentalO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    FundPending sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    FundRes sig rt gt sl lvl e a
fundamentalO sig rt _ _ (MkLeastRoles rsig _) _ gt g sl lvl (EVar x) a wd ss (LTyVar l lrt) =
    fundVarO sig rt rsig gt g sl lvl x a wd ss l lrt
fundamentalO sig rt _ _ _ _ gt g sl L0 (EVar x) _ _ ss (LTyVarR l _) = fundVarRO sig rt gt g sl x ss l
fundamentalO sig rt _ _ _ _ gt g sl L0 (EVar x) _ _ ss (LTyVarTR l _) = fundVarTRO sig rt gt g sl x ss l
fundamentalO sig rt _ _ _ _ gt _ sl L0 (EMatch m) _ _ _ LTyMatch = fundMatchO sig rt gt sl m
fundamentalO sig rt _ _ _ _ gt _ sl L0 EMultOne _ _ _ LTyMultOne = fundMultOneO sig rt gt sl
fundamentalO sig rt _ _ _ _ gt _ sl L0 EMultMany _ _ _ LTyMultMany = fundMultManyO sig rt gt sl
fundamentalO sig rt _ _ _ _ gt _ sl L0 (EMultMul p q) _ _ _ (LTyMultMul _ _) = fundMultMulO sig rt gt sl p q
fundamentalO sig rt _ _ _ _ gt _ sl L0 (ELit l) _ _ _ LTyLit = fundLitO sig rt gt sl l
fundamentalO sig rt ws ls lr pend gt g sl L1 e a wd ss (LTy0To1 d0) =
    fund0To1O sig rt gt g sl e a ss d0 (fundamentalO sig rt ws ls lr pend gt g sl L0 e a wd ss d0)
fundamentalO sig rt ws _ lr _ gt g sl _ (EAbsurd r co) _ wd ss der@(LTyAbsurd _ _ _) =
    fundAbsurdO sig rt ws lr gt g sl r co wd ss der
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) pend gt g sl lvl (ELam tm mp a body) _ _ ss der@(LTyLam _ ka de fr) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
        Is b ->
            fundLamO sig rt rsig gt g sl lvl tm mp a body b ss ka fr der (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr pend gt1 (ETerm a : g) sl1 lvl body b wd1 ss1 de)
fundamentalO sig rt ws ls lr pend gt g sl lvl (EApp f u) b wd ss der@(LTyApp df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp a _) ->
            fundAppO
                sig
                rt
                ws
                gt
                g
                sl
                lvl
                f
                u
                tm
                mf
                mp
                a
                b
                wd
                ss
                der
                (fundamentalO sig rt ws ls lr pend gt g sl lvl f (TArr tm mf mp a b) wd ss df)
                (fundamentalO sig rt ws ls lr pend gt g sl L0 u a wd ss de)
fundamentalO sig rt ws ls lr pend gt g sl lvl (ELamR _ _ _ a body) _ wd ss der@(LTyLamR _ _ _ de) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b -> pendBind pend gt sl wd ss der de (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr pend gt1 (ERet a : g) sl1 lvl body b wd1 ss1 de)
fundamentalO sig rt ws ls lr pend gt g sl lvl (EApp f u) _ wd ss der@(LTyAppR df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is tf -> case typeOfD sig g u (logicalToHasType sig de) of
            Is tu ->
                pendTwo
                    pend
                    gt
                    sl
                    wd
                    ss
                    der
                    df
                    de
                    (fundamentalO sig rt ws ls lr pend gt g sl lvl f tf wd ss df)
                    (fundamentalO sig rt ws ls lr pend gt g sl L0 u tu wd ss de)
fundamentalO sig rt ws ls lr pend gt g sl lvl (ETLam _ k body) _ wd ss der@(LTyTLamIdx _ _ de) =
    case typeOfD sig (EType k : g) body (logicalToHasType sig de) of
        Is b -> pendBind pend gt sl wd ss der de (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr pend gt1 (EType k : g) sl1 lvl body b wd1 ss1 de)
fundamentalO sig rt ws ls lr pend gt g sl lvl (ETApp e0 _) _ wd ss der@(LTyTAppIdx de _) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> pendOne pend gt sl wd ss der de (fundamentalO sig rt ws ls lr pend gt g sl lvl e0 te wd ss de)
fundamentalO sig rt ws ls lr pend gt g sl L1 (ETLam _ _ body) _ wd ss der@(LTyTLamType _ de) =
    case typeOfD sig (EType KType : g) body (logicalToHasType sig de) of
        Is b -> pendBind pend gt sl wd ss der de (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr pend gt1 (EType KType : g) sl1 L1 body b wd1 ss1 de)
fundamentalO sig rt ws ls lr pend gt g sl L1 (ETApp e0 _) _ wd ss der@(LTyTAppType de _) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> pendOne pend gt sl wd ss der de (fundamentalO sig rt ws ls lr pend gt g sl L1 e0 te wd ss de)
fundamentalO sig rt ws ls lr pend gt g sl lvl (ECoLam t1 t2 body) _ wd ss der@(LTyCoLam _ _ _ de) =
    case typeOfD sig (ECoer t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> pendBind pend gt sl wd ss der de (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr pend gt1 (ECoer t1 t2 : g) sl1 lvl body b wd1 ss1 de)
fundamentalO sig rt ws ls lr pend gt g sl lvl (ECoLamR t1 t2 body) _ wd ss der@(LTyCoLamR _ _ _ de) =
    case typeOfD sig (ECoerR t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> pendBind pend gt sl wd ss der de (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr pend gt1 (ECoerR t1 t2 : g) sl1 lvl body b wd1 ss1 de)
fundamentalO sig rt ws ls lr pend gt g sl lvl (ECoApp f _) _ wd ss der@(LTyCoApp df _) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is tf -> pendOne pend gt sl wd ss der df (fundamentalO sig rt ws ls lr pend gt g sl lvl f tf wd ss df)
fundamentalO sig rt ws ls lr pend gt g sl lvl (ECoAppR f _) _ wd ss der@(LTyCoAppR df _) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is tf -> pendOne pend gt sl wd ss der df (fundamentalO sig rt ws ls lr pend gt g sl lvl f tf wd ss df)
fundamentalO sig rt ws ls lr pend gt g sl L0 (ECast e0 _) _ wd ss der@(LTyCastPrim de _) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> pendOne pend gt sl wd ss der de (fundamentalO sig rt ws ls lr pend gt g sl L0 e0 te wd ss de)
fundamentalO sig rt ws ls lr pend gt g sl L0 (ECast e0 _) _ wd ss der@(LTyCast de _ _) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> pendOne pend gt sl wd ss der de (fundamentalO sig rt ws ls lr pend gt g sl L0 e0 te wd ss de)
fundamentalO sig rt ws ls lr pend gt g sl L0 (ECastR e0 _) _ wd ss der@(LTyCastRPrim de _) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> pendOne pend gt sl wd ss der de (fundamentalO sig rt ws ls lr pend gt g sl L0 e0 te wd ss de)
fundamentalO sig rt ws ls lr pend gt g sl L0 (ECastR e0 _) _ wd ss der@(LTyCastR de _ _) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> pendOne pend gt sl wd ss der de (fundamentalO sig rt ws ls lr pend gt g sl L0 e0 te wd ss de)
fundamentalO sig rt ws ls lr pend gt g sl L0 (ECon _ _ _ _ _ _ es) _ wd ss der@(LTyCon _ _ _ slots) =
    pendCon pend gt sl wd ss der (fundSlotsO sig rt ws ls lr pend gt g sl es wd ss slots)
fundamentalO sig rt ws ls lr pend gt g sl lvl (ECaseMatch e0 _ m u) r wd ss der@(LTyCaseMatch de _ dm du) =
    pendThree
        pend
        gt
        sl
        wd
        ss
        der
        de
        dm
        du
        (fundamentalO sig rt ws ls lr pend gt g sl L0 e0 TMatchability wd ss de)
        (fundamentalO sig rt ws ls lr pend gt g sl lvl m r wd ss dm)
        (fundamentalO sig rt ws ls lr pend gt g sl lvl u r wd ss du)
fundamentalO sig rt ws ls lr pend gt g sl lvl (ECaseLit e0 _ _ arms def) r wd ss der@(LTyCaseLit de _ _ lbs ddef) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te ->
            pendCaseLit
                pend
                gt
                sl
                wd
                ss
                der
                de
                ddef
                (fundamentalO sig rt ws ls lr pend gt g sl L0 e0 te wd ss de)
                (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr pend gt1 (ETerm te : g) sl1 lvl def (shiftTy Zero r) wd1 ss1 ddef)
                (\gt1 sl1 wd1 ss1 -> fundLitsO sig rt ws ls lr pend gt1 (ETerm te : g) sl1 lvl arms wd1 ss1 lbs)
fundamentalO sig rt ws ls lr pend gt g sl L0 (ECase _ e0 _ alts) _ wd ss der@(LTyCase _ de _ _ _ lalts) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te ->
            pendCase
                pend
                gt
                sl
                wd
                ss
                der
                de
                (fundamentalO sig rt ws ls lr pend gt g sl L0 e0 te wd ss de)
                (fundAltsO sig rt ws ls lr pend gt g sl alts wd ss lalts)
fundamentalO sig rt ws ls lr pend gt g sl L0 (ECaseR _ _ e0 _ _ alts) _ wd ss der@(LTyCaseR _ de _ _ _ _ _ lalts) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te ->
            pendCaseR
                pend
                gt
                sl
                wd
                ss
                der
                de
                (fundamentalO sig rt ws ls lr pend gt g sl L0 e0 te wd ss de)
                (fundAltsRO sig rt ws ls lr pend gt g sl alts wd ss lalts)
fundamentalO sig rt ws ls lr pend gt g sl lvl (ELet _ a e0 body) _ wd ss der@(LTyLet _ ka de db _ _) =
    case isLevel ka of
        Is lvl1 -> case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
            Is r ->
                pendLet
                    pend
                    gt
                    sl
                    wd
                    ss
                    der
                    de
                    db
                    (fundamentalO sig rt ws ls lr pend gt g sl lvl1 e0 a wd ss de)
                    (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr pend gt1 (ETerm a : g) sl1 lvl body r wd1 ss1 db)

-- | The alternatives of 'LTyCase' with their results.
fundAltsO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    FundPending sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (alts :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalAltsOk sig g q alts cs ts r ->
    AltsIH sig rt gt sl g q alts cs ts r
fundAltsO _ _ _ _ _ _ _ _ _ [] _ _ LAltsNil = AIHNil
fundAltsO sig rt ws ls lr pend gt g sl (alt : alts) wd ss (LAltsCons sm da rest) =
    case typeOfD sig g alt (logicalToHasType sig da) of
        Is ta -> AIHCons sm da (fundamentalO sig rt ws ls lr pend gt g sl L0 alt ta wd ss da) (fundAltsO sig rt ws ls lr pend gt g sl alts wd ss rest)

-- | The alternatives of 'LTyCaseR' with their results.
fundAltsRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    FundPending sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (alts :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    AltsRIH sig rt gt sl g q alts cs ts i d j r
fundAltsRO _ _ _ _ _ _ _ _ _ [] _ _ LAltsRNil = ARIHNil
fundAltsRO sig rt ws ls lr pend gt g sl (alt : alts) wd ss (LAltsRCons fo fm da rest) =
    case typeOfD sig g alt (logicalToHasType sig da) of
        Is ta -> ARIHCons fo fm da (fundamentalO sig rt ws ls lr pend gt g sl L0 alt ta wd ss da) (fundAltsRO sig rt ws ls lr pend gt g sl alts wd ss rest)

-- | The slots of 'LTyCon' with the results of the fields.
fundSlotsO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    FundPending sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (es :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalSlotsOk sig g slots xs kos es env ->
    SlotsIH sig rt gt sl g slots xs kos es env
fundSlotsO _ _ _ _ _ _ _ _ _ [] _ _ LSlotsNil = SIHNil
fundSlotsO sig rt ws ls lr pend gt g sl es wd ss (LSlotsExIdx kx rest) =
    SIHExIdx kx (fundSlotsO sig rt ws ls lr pend gt g sl es wd ss rest)
fundSlotsO sig rt ws ls lr pend gt g sl es wd ss (LSlotsEq kco rest) =
    SIHEq kco (fundSlotsO sig rt ws ls lr pend gt g sl es wd ss rest)
fundSlotsO sig rt ws ls lr pend gt g sl es wd ss (LSlotsEqR kco rest) =
    SIHEqR kco (fundSlotsO sig rt ws ls lr pend gt g sl es wd ss rest)
fundSlotsO sig rt ws ls lr pend gt g sl (e : es) wd ss (LSlotsPrim de rest) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> SIHPrim de (fundamentalO sig rt ws ls lr pend gt g sl L0 e te wd ss de) (fundSlotsO sig rt ws ls lr pend gt g sl es wd ss rest)
fundSlotsO sig rt ws ls lr pend gt g sl (e : es) wd ss (LSlotsField de rest) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> SIHField de (fundamentalO sig rt ws ls lr pend gt g sl L0 e te wd ss de) (fundSlotsO sig rt ws ls lr pend gt g sl es wd ss rest)

-- | The literal branches of 'LTyCaseLit' with their results.
fundLitsO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    FundPending sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (es :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalLitBranches sig g lvl ks es t ->
    LitIH sig rt gt sl g lvl ks es t
fundLitsO _ _ _ _ _ _ _ _ _ _ [] _ _ LLBNil = LIHNil
fundLitsO sig rt ws ls lr pend gt g sl lvl (e : es) wd ss (LLBCons de rest) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> LIHCons de (fundamentalO sig rt ws ls lr pend gt g sl lvl e te wd ss de) (fundLitsO sig rt ws ls lr pend gt g sl lvl es wd ss rest)
