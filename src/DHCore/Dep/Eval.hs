{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Progress for the second kernel: a closed typed expression is a value or
takes a step. The step relation is in "DHCore.Dep.Step". The push of a cast
into a constructor needs consistency ('DHCore.Dep.Agree.closedCon' and
"DHCore.Dep.Complete"): the right type of the coercion is a datatype type,
and 'coRight' or 'rcoRight' computes it.
-}
module DHCore.Dep.Eval (
    Progress (..),
    progress (..),
) where

import DHCore.Dep.Agree (JoinCon (..), closedCon)
import DHCore.Dep.Complete (
    proIndex,
    rClosedAllNotCoArr,
    rClosedAllNotPi,
    rClosedArrNotAll,
    rClosedArrNotCoArr,
    rClosedArrNotPi,
    rClosedDataEq,
    rClosedDataNotAll,
    rClosedDataNotArr,
    rClosedDataNotCoArr,
    rClosedDataNotPi,
    rClosedPiNotCoArr,
 )
import DHCore.Dep.Context
import DHCore.Dep.Ends (coRight, rcoRight)
import DHCore.Dep.Fresh (Neq (..), neqIrrefl)
import DHCore.Dep.Preserve (CoEndsOk (..), RCoEndsOk (..), coEndsOk, rcoEndsOk)
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles, inferLeastRoles)
import DHCore.Dep.Sig (FieldsOf (..), RoleTable, lookupUnique)
import DHCore.Dep.Step
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Typing (Lt (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A closed typed expression is a value or takes a step.
data Progress (sig :: Sig) (e :: Expr) where
    Done :: Value sig e -> Progress sig e
    Next :: foreach (e' :: Expr) -> Step sig e e' -> Progress sig e

-- | Comparison of two natural numbers with equality or inequality evidence.
data CmpNat (x :: Nat) (y :: Nat) where
    CmpEq :: CmpNat x x
    CmpNeq :: Neq x y -> CmpNat x y

-- | Decide equality or inequality of two natural numbers.
cmpNat :: foreach (x :: Nat) (y :: Nat) -> CmpNat x y
cmpNat Zero Zero = CmpEq
cmpNat Zero (Succ _) = CmpNeq (NeqGt LtZero)
cmpNat (Succ _) Zero = CmpNeq (NeqLt LtZero)
cmpNat (Succ x) (Succ y) = case cmpNat x y of
    CmpEq -> CmpEq
    CmpNeq (NeqLt p) -> CmpNeq (NeqLt (LtSucc p))
    CmpNeq (NeqGt p) -> CmpNeq (NeqGt (LtSucc p))

-- | Progress for closed well-typed expressions.
progress ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    Progress sig e
progress sig ws e d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> progressWith sig ws rt lr e d

-- | Progress given the signature's inferred least sound role table.
progressWith ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    Progress sig e
progressWith _ _ _ _ (EVar _) (TyVar l) = case l of {}
progressWith _ _ _ _ (EVar _) (TyVarR l) = case l of {}
progressWith _ _ _ _ (EVar _) (TyVarTR l) = case l of {}
progressWith _ _ _ _ (ELam _ _) _ = Done VLam
progressWith _ _ _ _ (ELamR _ _) _ = Done VLamR
progressWith _ _ _ _ (ETLam _ _) _ = Done VTLam
progressWith _ _ _ _ (ECoLam _ _ _) _ = Done VCoLam
progressWith _ _ _ _ (ECon _ _ _ _ _ _ _) _ = Done VCon
progressWith sig ws rt lr (EApp f e) (TyApp df _) = case progressWith sig ws rt lr f df of
    Next f' s -> Next (EApp f' e) (SAppL s)
    Done v -> appStep sig rt lr f e v df
progressWith sig ws rt lr (EApp f e) (TyAppR df _) = case progressWith sig ws rt lr f df of
    Next f' s -> Next (EApp f' e) (SAppL s)
    Done v -> appStepR sig rt lr f e v df
progressWith sig ws rt lr (ETApp e t) (TyTApp de _) = case progressWith sig ws rt lr e de of
    Next e' s -> Next (ETApp e' t) (STAppL s)
    Done v -> tappStep sig rt lr e t v de
progressWith sig ws rt lr (ECoApp f co) (TyCoApp df _) = case progressWith sig ws rt lr f df of
    Next f' s -> Next (ECoApp f' co) (SCoAppL s)
    Done v -> coappStep sig rt lr f co v df
progressWith sig ws rt lr (ECast e co) (TyCast de dco _) = case progressWith sig ws rt lr e de of
    Next e' s -> Next (ECast e' co) (SCastCong s)
    Done v -> castStep sig e co v de dco
progressWith sig ws rt lr (ECastR e rco) (TyCastR de drco kt) = case progressWith sig ws rt lr e de of
    Next e' s -> Next (ECastR e' rco) (SCastRCong s)
    Done v -> castRStep sig rt lr e rco v de drco kt
progressWith sig ws rt lr (ECase e r alts) (TyCase de l _ _ ok) = case progressWith sig ws rt lr e de of
    Next e' s -> Next (ECase e' r alts) (SCaseScrut s)
    Done v -> caseStep sig rt lr e r alts v de l ok
progressWith sig ws rt lr (ECaseR i e co r alts) (TyCaseR de _ _ idx l _ ok) = case progressWith sig ws rt lr e de of
    Next e' s -> Next (ECaseR i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut s)
    Done v -> caseRStep sig rt lr i e co r alts v de idx l ok
progressWith _ _ _ _ (ELet _ e b) _ = Next (substE Zero (termRepl e) b) SLet
progressWith _ _ _ _ (EFix a e) _ = Next (substE Zero (termRepl (EFix a e)) e) SFix
progressWith sig ws _ _ (EAbsurd _ co) (TyAbsurd dco ap _) = absurdClosed sig ws co dco ap
progressWith _ _ _ _ (ETy _) d = case d of {}

-- | Canonical forms at an ordinary function type.
appStep ::
    forall a b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (f :: Expr) (e :: Expr) ->
    Value sig f ->
    HasType sig [] f (TArr a b) ->
    Progress sig (EApp f e)
appStep _ _ _ f e VLam _ = case f of
    ELam _ body -> Next (substE Zero (termRepl e) body) SBeta
appStep _ _ _ _ _ VLamR d = case d of {}
appStep _ _ _ _ _ VTLam d = case d of {}
appStep _ _ _ _ _ VCoLam d = case d of {}
appStep _ _ _ _ _ VCon d = case d of {}
appStep sig rt lr f e (VCastR crv) (TyCastR dv drco _) = case f of
    ECastR v rco -> appCastRStep sig rt lr v rco e crv dv drco

-- | Application of a representational-cast value at an arrow type.
appCastRStep ::
    forall t1 a b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) (e :: Expr) ->
    CastRValue sig v rco ->
    HasType sig [] v t1 ->
    RCoHas sig [] rco t1 (TArr a b) ->
    Progress sig (EApp (ECastR v rco) e)
appCastRStep _ _ _ v rco e (CRVLam LVLam) _ _ =
    Next (ECastR (EApp v (ECastR e (RCoSym (RCoDom rco)))) (RCoCod rco)) SPushRApp
appCastRStep sig rt lr _ rco _ (CRVLam LVLamR) TyLamR{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case piParts (IsTy u1) of
        PiParts a1 b1 -> case arrParts (IsTy u2) of
            ArrParts a2 b2 -> rClosedArrNotPi sig rt (RCoSym rco) a2 b2 a1 b1 lr (RCSym drco)
appCastRStep sig rt lr _ rco _ (CRVLam LVTLam) TyTLam{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case allBody (IsTy u1) of
        IsTy b1 -> case arrParts (IsTy u2) of
            ArrParts a2 b2 -> rClosedArrNotAll sig rt (RCoSym rco) a2 b2 b1 lr (RCSym drco)
appCastRStep sig rt lr _ rco _ (CRVLam LVCoLam) TyCoLam{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case coArrParts (IsTy u1) of
        CoArrParts t1' t2' b1 -> case arrParts (IsTy u2) of
            ArrParts a2 b2 -> rClosedArrNotCoArr sig rt (RCoSym rco) a2 b2 t1' t2' b1 lr (RCSym drco)
appCastRStep sig rt lr _ rco _ (CRVNew _ _) (TyCon l _ _ _) drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case conParts (IsTy u1) of
        ConParts d0 ts0 -> case arrParts (IsTy u2) of
            ArrParts a2 b2 -> rClosedDataNotArr sig rt rco d0 ts0 a2 b2 lr l drco

-- | Canonical forms at a dependent function type.
appStepR ::
    forall a b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (f :: Expr) (e :: Expr) ->
    Value sig f ->
    HasType sig [] f (TPi a b) ->
    Progress sig (EApp f e)
appStepR _ _ _ f e VLamR _ = case f of
    ELamR _ body -> Next (substE Zero (termRepl e) body) SBetaR
appStepR _ _ _ _ _ VLam d = case d of {}
appStepR _ _ _ _ _ VTLam d = case d of {}
appStepR _ _ _ _ _ VCoLam d = case d of {}
appStepR _ _ _ _ _ VCon d = case d of {}
appStepR sig rt lr f e (VCastR crv) (TyCastR dv drco _) = case f of
    ECastR v rco -> appRCastRStep sig rt lr v rco e crv dv drco

-- | Application of a representational-cast value at a dependent function type.
appRCastRStep ::
    forall t1 a b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) (e :: Expr) ->
    CastRValue sig v rco ->
    HasType sig [] v t1 ->
    RCoHas sig [] rco t1 (TPi a b) ->
    Progress sig (EApp (ECastR v rco) e)
appRCastRStep _ _ _ v rco e (CRVLam LVLamR) _ _ =
    Next (ECastR (EApp v (ECastR e (RCoSym (RCoPiDom rco)))) (RCoInstR rco e)) SPushRAppR
appRCastRStep sig rt lr _ rco _ (CRVLam LVLam) TyLam{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case arrParts (IsTy u1) of
        ArrParts a1 b1 -> case piParts (IsTy u2) of
            PiParts a2 b2 -> rClosedArrNotPi sig rt rco a1 b1 a2 b2 lr drco
appRCastRStep sig rt lr _ rco _ (CRVLam LVTLam) TyTLam{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case allBody (IsTy u1) of
        IsTy b1 -> case piParts (IsTy u2) of
            PiParts a2 b2 -> rClosedAllNotPi sig rt rco b1 a2 b2 lr drco
appRCastRStep sig rt lr _ rco _ (CRVLam LVCoLam) TyCoLam{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case coArrParts (IsTy u1) of
        CoArrParts t1' t2' b1 -> case piParts (IsTy u2) of
            PiParts a2 b2 -> rClosedPiNotCoArr sig rt (RCoSym rco) a2 b2 t1' t2' b1 lr (RCSym drco)
appRCastRStep sig rt lr _ rco _ (CRVNew _ _) (TyCon l _ _ _) drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case conParts (IsTy u1) of
        ConParts d0 ts0 -> case piParts (IsTy u2) of
            PiParts a2 b2 -> rClosedDataNotPi sig rt rco d0 ts0 a2 b2 lr l drco

-- | Canonical forms at a universal type.
tappStep ::
    forall k b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (e :: Expr) (t :: Ty) ->
    Value sig e ->
    HasType sig [] e (TAll k b) ->
    Progress sig (ETApp e t)
tappStep _ _ _ e t VTLam _ = case e of
    ETLam _ body -> Next (substE Zero (typeRepl t) body) STBeta
tappStep _ _ _ _ _ VLam d = case d of {}
tappStep _ _ _ _ _ VLamR d = case d of {}
tappStep _ _ _ _ _ VCoLam d = case d of {}
tappStep _ _ _ _ _ VCon d = case d of {}
tappStep sig rt lr e t (VCastR crv) (TyCastR dv drco _) = case e of
    ECastR v rco -> tappCastRStep sig rt lr v rco t crv dv drco

-- | Type application of a representational-cast value at a universal type.
tappCastRStep ::
    forall t1 k b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) (t :: Ty) ->
    CastRValue sig v rco ->
    HasType sig [] v t1 ->
    RCoHas sig [] rco t1 (TAll k b) ->
    Progress sig (ETApp (ECastR v rco) t)
tappCastRStep _ _ _ v rco t (CRVLam LVTLam) _ _ =
    Next (ECastR (ETApp v t) (RCoInst rco t)) SPushRTApp
tappCastRStep sig rt lr _ rco _ (CRVLam LVLam) TyLam{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case arrParts (IsTy u1) of
        ArrParts a1 b1 -> case allBody (IsTy u2) of
            IsTy b2 -> rClosedArrNotAll sig rt rco a1 b1 b2 lr drco
tappCastRStep sig rt lr _ rco _ (CRVLam LVLamR) TyLamR{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case piParts (IsTy u1) of
        PiParts a1 b1 -> case allBody (IsTy u2) of
            IsTy b2 -> rClosedAllNotPi sig rt (RCoSym rco) b2 a1 b1 lr (RCSym drco)
tappCastRStep sig rt lr _ rco _ (CRVLam LVCoLam) TyCoLam{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case coArrParts (IsTy u1) of
        CoArrParts t1' t2' b1 -> case allBody (IsTy u2) of
            IsTy b2 -> rClosedAllNotCoArr sig rt (RCoSym rco) b2 t1' t2' b1 lr (RCSym drco)
tappCastRStep sig rt lr _ rco _ (CRVNew _ _) (TyCon l _ _ _) drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case conParts (IsTy u1) of
        ConParts d0 ts0 -> case allBody (IsTy u2) of
            IsTy b2 -> rClosedDataNotAll sig rt rco d0 ts0 b2 lr l drco

-- | Canonical forms at a coercion function type.
coappStep ::
    forall t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (f :: Expr) (co :: Co) ->
    Value sig f ->
    HasType sig [] f (TCoArr t1 t2 b) ->
    Progress sig (ECoApp f co)
coappStep _ _ _ f co VCoLam _ = case f of
    ECoLam _ _ body -> Next (substE Zero (coerRepl co) body) SCoBeta
coappStep _ _ _ _ _ VLam d = case d of {}
coappStep _ _ _ _ _ VLamR d = case d of {}
coappStep _ _ _ _ _ VTLam d = case d of {}
coappStep _ _ _ _ _ VCon d = case d of {}
coappStep sig rt lr f co (VCastR crv) (TyCastR dv drco _) = case f of
    ECastR v rco -> coappCastRStep sig rt lr v rco co crv dv drco

-- | Coercion application of a representational-cast value at a coercion function type.
coappCastRStep ::
    forall u1 t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) (co :: Co) ->
    CastRValue sig v rco ->
    HasType sig [] v u1 ->
    RCoHas sig [] rco u1 (TCoArr t1 t2 b) ->
    Progress sig (ECoApp (ECastR v rco) co)
coappCastRStep _ _ _ v rco co (CRVLam LVCoLam) _ _ =
    Next
        (ECastR (ECoApp v (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
        SPushRCoApp
coappCastRStep sig rt lr _ rco _ (CRVLam LVLam) TyLam{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case arrParts (IsTy u1) of
        ArrParts a1 b1 -> case coArrParts (IsTy u2) of
            CoArrParts v1 v2 b2 -> rClosedArrNotCoArr sig rt rco a1 b1 v1 v2 b2 lr drco
coappCastRStep sig rt lr _ rco _ (CRVLam LVLamR) TyLamR{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case piParts (IsTy u1) of
        PiParts a1 b1 -> case coArrParts (IsTy u2) of
            CoArrParts v1 v2 b2 -> rClosedPiNotCoArr sig rt rco a1 b1 v1 v2 b2 lr drco
coappCastRStep sig rt lr _ rco _ (CRVLam LVTLam) TyTLam{} drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case allBody (IsTy u1) of
        IsTy b1 -> case coArrParts (IsTy u2) of
            CoArrParts v1 v2 b2 -> rClosedAllNotCoArr sig rt rco b1 v1 v2 b2 lr drco
coappCastRStep sig rt lr _ rco _ (CRVNew _ _) (TyCon l _ _ _) drco = case rcoEnds sig [] rco drco of
    IsTy2 u1 u2 -> case conParts (IsTy u1) of
        ConParts d0 ts0 -> case coArrParts (IsTy u2) of
            CoArrParts v1 v2 b2 -> rClosedDataNotCoArr sig rt rco d0 ts0 v1 v2 b2 lr l drco

{- | A nominal cast of a value: a lambda downgrades to a representational
cast via 'RCoSub', a representational cast collapses, and a constructor
takes the cast into its fields.
-}
castStep ::
    forall t1 t2.
    foreach (sig :: Sig) (v :: Expr) (co :: Co) ->
    Value sig v ->
    HasType sig [] v t1 ->
    CoHas sig [] co t1 t2 ->
    Progress sig (ECast v co)
castStep _ v co VLam _ _ = Next (ECastR v (RCoSub co)) (SCastLam LVLam)
castStep _ v co VLamR _ _ = Next (ECastR v (RCoSub co)) (SCastLam LVLamR)
castStep _ v co VTLam _ _ = Next (ECastR v (RCoSub co)) (SCastLam LVTLam)
castStep _ v co VCoLam _ _ = Next (ECastR v (RCoSub co)) (SCastLam LVCoLam)
castStep _ v co (VCastR crv) _ _ = case v of
    ECastR v0 rco -> Next (ECastR v0 (RCoTrans rco (RCoSub co))) (SCastNomR crv)
castStep sig v co VCon TyCon{} dco = case v of
    ECon d j _ ord xs kos es -> case coEnds sig [] co dco of
        IsTy2 _ u2 -> case coEndsOk sig [] co NCNil dco of
            CoEndsOk _ eq -> pushStep d j ord xs kos es co u2 eq (conOf (closedCon sig co dco))

-- | A representational cast of a value.
castRStep ::
    forall t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) ->
    Value sig v ->
    HasType sig [] v t1 ->
    RCoHas sig [] rco t1 t2 ->
    HasKind sig [] t2 KType ->
    Progress sig (ECastR v rco)
castRStep _ _ _ _ _ VLam _ _ _ = Done (VCastR (CRVLam LVLam))
castRStep _ _ _ _ _ VLamR _ _ _ = Done (VCastR (CRVLam LVLamR))
castRStep _ _ _ _ _ VTLam _ _ _ = Done (VCastR (CRVLam LVTLam))
castRStep _ _ _ _ _ VCoLam _ _ _ = Done (VCastR (CRVLam LVCoLam))
castRStep _ _ _ v r2 (VCastR crv) _ _ _ = case v of
    ECastR v0 r1 -> Next (ECastR v0 (RCoTrans r1 r2)) (SCastRTrans crv)
castRStep sig rt lr v rco VCon (TyCon l _ _ _) drco kt = case v of
    ECon d j ts ord xs kos es -> case rcoEnds sig [] rco drco of
        IsTy2 _ u2 -> case rcoEndsOk sig [] rco NCNil drco of
            RCoEndsOk _ eq -> castRConStep sig rt lr d j ts ord xs kos es rco u2 eq l drco kt

-- | Representational cast of a constructor: push into same datatype, or keep as a newtype value.
castRConStep ::
    forall ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) (u2 :: Ty) ->
    rcoRight sig rco :~: Just u2 ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (TCon d ts) u2 ->
    HasKind sig [] u2 KType ->
    Progress sig (ECastR (ECon d j ts ord xs kos es) rco)
castRConStep sig rt lr d j ts ord xs kos es rco (TCon d2 ts2) eq l drco (KCon l2 _) =
    case rClosedDataEq sig rt rco lr l l2 drco of
        Refl ->
            Next
                (ECon d j ts2 ord xs (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                (SPushRCon eq)
castRConStep _ _ _ d _ _ _ _ _ _ _ (TCon d2 _) eq l _ (KNew l2 _) =
    case cmpNat d d2 of
        CmpEq -> case lookupUnique l l2 of {}
        CmpNeq neq -> Done (VCastR (CRVNew neq eq))
castRConStep sig rt lr d _ ts _ _ _ _ rco (TArr a b) _ l drco (KArr _ _) =
    rClosedDataNotArr sig rt rco d ts a b lr l drco
castRConStep sig rt lr d _ ts _ _ _ _ rco (TAll _ b) _ l drco (KAll _ _) =
    rClosedDataNotAll sig rt rco d ts b lr l drco
castRConStep sig rt lr d _ ts _ _ _ _ rco (TPi a b) _ l drco (KPi _ _) =
    rClosedDataNotPi sig rt rco d ts a b lr l drco
castRConStep sig rt lr d _ ts _ _ _ _ rco (TCoArr t1 t2 b) _ l drco (KCoArr _ _ _) =
    rClosedDataNotCoArr sig rt rco d ts t1 t2 b lr l drco
castRConStep _ _ _ _ _ _ _ _ _ _ _ (TVar _) _ _ _ (KVarT l) = case l of {}
castRConStep _ _ _ _ _ _ _ _ _ _ _ (TPro _ _ _) _ _ _ kt = case kt of {}
castRConStep _ _ _ _ _ _ _ _ _ _ _ (TTm _) _ _ _ kt = case kt of {}

-- | The right type of a coercion from a datatype type is a datatype type.
type IsCon :: Nat -> Ty -> Type
data IsCon d t where
    IsCon :: IsCon d (TCon d ts)

-- | See 'IsCon'.
conOf :: JoinCon d ts t -> IsCon d t
conOf (JoinCon _) = IsCon

-- | The push of a cast into a constructor, at the computed right type.
pushStep ::
    forall sig ts.
    foreach (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (co :: Co) (u :: Ty) ->
    coRight sig co :~: Just u ->
    IsCon d u ->
    Progress sig (ECast (ECon d j ts ord xs kos es) co)
pushStep d j ord xs kos es co u eq IsCon = case u of
    TCon _ ts' -> Next (ECon d j ts' ord xs (pushKosOrd ord j co xs Zero kos es kos es) (pushEsOrd ord j co xs Zero kos es kos es)) (SPush eq)

-- | Evidence that a type is an algebraic datatype application.
data IsDataTy (sig :: Sig) (t :: Ty) where
    IsDataTy :: Lookup sig d (MkDecl ks cs) -> IsDataTy sig (TCon d ts)

-- | A representational-cast value cannot have an algebraic datatype type.
castRNotData ::
    forall (e :: Expr).
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) (u1 :: Ty) (u2 :: Ty) ->
    CastRValue sig v rco ->
    HasType sig [] v u1 ->
    RCoHas sig [] rco u1 u2 ->
    IsDataTy sig u2 ->
    Progress sig e
castRNotData sig rt lr _ rco u1 u2 crv dv drco (IsDataTy l) = case u2 of
    TCon d2 ts2 -> case crv of
        CRVLam LVLam -> case dv of
            TyLam{} -> case u1 of
                TArr a1 b1 -> rClosedDataNotArr sig rt (RCoSym rco) d2 ts2 a1 b1 lr l (RCSym drco)
        CRVLam LVLamR -> case dv of
            TyLamR{} -> case u1 of
                TPi a1 b1 -> rClosedDataNotPi sig rt (RCoSym rco) d2 ts2 a1 b1 lr l (RCSym drco)
        CRVLam LVTLam -> case dv of
            TyTLam{} -> case u1 of
                TAll _ b1 -> rClosedDataNotAll sig rt (RCoSym rco) d2 ts2 b1 lr l (RCSym drco)
        CRVLam LVCoLam -> case dv of
            TyCoLam{} -> case u1 of
                TCoArr t1' t2' b1 -> rClosedDataNotCoArr sig rt (RCoSym rco) d2 ts2 t1' t2' b1 lr l (RCSym drco)
        CRVNew neq eq1 -> case dv of
            TyCon l0 _ _ _ -> case rcoEndsOk sig [] rco NCNil drco of
                RCoEndsOk _ eq2 -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> case rClosedDataEq sig rt rco lr l0 l drco of
                            Refl -> neqIrrefl neq

{- | Canonical forms at a datatype: an ordinary match takes the alternative
of the constructor.
-}
caseStep ::
    forall d ts ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    Value sig e ->
    HasType sig [] e (TCon d ts) ->
    Lookup sig d (MkDecl ks cs) ->
    AltsOk sig [] alts cs ts r ->
    Progress sig (ECase e r alts)
caseStep _ _ _ e _ alts VCon (TyCon l' lc _ _) l ok = case e of
    ECon _ _ _ ord xs kos es -> case lookupUnique l l' of
        Refl -> case pickAlt alts ok lc of
            Picked alt la -> Next (applyOrd ord alt xs kos es) (SCase la)
caseStep sig rt lr e _ _ (VCastR crv) (TyCastR dv drco _) l _ = case e of
    ECastR v rco -> case rcoEnds sig [] rco drco of
        IsTy2 u1 u2 -> castRNotData sig rt lr v rco u1 u2 crv dv drco (IsDataTy l)
caseStep _ _ _ _ _ _ VLam d _ _ = case d of {}
caseStep _ _ _ _ _ _ VLamR d _ _ = case d of {}
caseStep _ _ _ _ _ _ VTLam d _ _ = case d of {}
caseStep _ _ _ _ _ _ VCoLam d _ _ = case d of {}

{- | Canonical forms at an index datatype: a retained match takes the
alternative of the constructor.
-}
caseRStep ::
    forall d cs j0.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    Value sig e ->
    HasType sig [] e (TCon d []) ->
    IdxDecl sig d ->
    Lookup sig d (MkDecl [] cs) ->
    AltsROk sig [] alts cs i d j0 r ->
    Progress sig (ECaseR i e co r alts)
caseRStep _ _ _ _ e co _ alts VCon d idx l ok = case e of
    ECon _ _ [] ord [] [] es -> case d of
        TyCon l' lc _ _ -> case lookupUnique l l' of
            Refl -> case pickAltR alts ok lc of
                Picked alt la -> Next (ECoApp (applyOrd ord alt [] [] es) co) (SCaseR la)
    ECon _ _ (_ : _) _ _ _ _ -> case d of {}
    ECon _ _ [] _ (_ : _) _ _ -> case d of
        TyCon l' lc _ slotsOk -> case lookupUnique l l' of
            Refl -> case idxConsOf idx l of
                IdxConsOf _ ic -> case vanillaAt ic lc of
                    IsVanilla fo -> slotsNoEx fo slotsOk
    ECon _ _ [] _ [] (_ : _) _ -> case d of
        TyCon l' lc _ slotsOk -> case lookupUnique l l' of
            Refl -> case idxConsOf idx l of
                IdxConsOf _ ic -> case vanillaAt ic lc of
                    IsVanilla fo -> slotsNoEq fo slotsOk
caseRStep sig rt lr _ e _ _ _ (VCastR crv) (TyCastR dv drco _) _ l _ = case e of
    ECastR v rco -> case rcoEnds sig [] rco drco of
        IsTy2 u1 u2 -> castRNotData sig rt lr v rco u1 u2 crv dv drco (IsDataTy l)
caseRStep _ _ _ _ _ _ _ _ VLam d _ _ _ = case d of {}
caseRStep _ _ _ _ _ _ _ _ VLamR d _ _ _ = case d of {}
caseRStep _ _ _ _ _ _ _ _ VTLam d _ _ _ = case d of {}
caseRStep _ _ _ _ _ _ _ _ VCoLam d _ _ _ = case d of {}

-- | A vanilla constructor: no existentials and no equations.
type IsVanilla :: Con -> Type
data IsVanilla con where
    IsVanilla :: FieldsOf slots fs -> IsVanilla (MkCon slots)

-- | The constructors of an index datatype are vanilla.
vanillaAt :: IdxCons sig fl cs -> Lookup cs j con -> IsVanilla con
vanillaAt IdxConsNil lc = case lc of {}
vanillaAt (IdxConsCons fo _ _) Here = IsVanilla fo
vanillaAt (IdxConsCons _ _ ic) (There lc) = vanillaAt ic lc

-- | A vanilla constructor takes no existential types.
slotsNoEx :: FieldsOf slots fs -> SlotsOk sig g slots (x : xs) kos es env -> a
slotsNoEx (FieldsOfCons fo) (SlotsField _ rest) = slotsNoEx fo rest
slotsNoEx FieldsOfNil ok = case ok of {}

-- | A vanilla constructor takes no equation coercions.
slotsNoEq :: FieldsOf slots fs -> SlotsOk sig g slots xs (k : kos) es env -> a
slotsNoEq (FieldsOfCons fo) (SlotsField _ rest) = slotsNoEq fo rest
slotsNoEq FieldsOfNil ok = case ok of {}

{- | A closed 'EAbsurd' is not well typed: consistency. See Note [Omitted
alternatives] in "DHCore.Dep.Typing".
-}
absurdClosed ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co t1 t2 ->
    Apart t1 t2 ->
    a
absurdClosed sig ws co dco (ApartPro n) = case proIndex sig ws co dco of
    Refl -> neqIrrefl n

-- | An alternative at a known position.
data Picked (alts :: List Expr) (i :: Nat) where
    Picked :: foreach (alt :: Expr) -> Lookup alts i alt -> Picked alts i

-- | Find the alternative of constructor @i@ of an ordinary match.
pickAlt ::
    forall sig g cs ts r i fs.
    foreach (alts :: List Expr) ->
    AltsOk sig g alts cs ts r ->
    Lookup cs i fs ->
    Picked alts i
pickAlt [] AltsNil lc = case lc of {}
pickAlt (alt : _) (AltsCons _ _) Here = Picked alt Here
pickAlt (_ : alts) (AltsCons _ ok) (There lc) = case pickAlt alts ok lc of
    Picked a la -> Picked a (There la)

-- | Find the alternative of constructor @j@ of a retained match.
pickAltR ::
    forall sig g cs ix d j0 r j fs.
    foreach (alts :: List Expr) ->
    AltsROk sig g alts cs ix d j0 r ->
    Lookup cs j fs ->
    Picked alts j
pickAltR [] AltsRNil lc = case lc of {}
pickAltR (alt : _) (AltsRCons _ _ _) Here = Picked alt Here
pickAltR (_ : alts) (AltsRCons _ _ ok) (There lc) = case pickAltR alts ok lc of
    Picked a la -> Picked a (There la)
