{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Transport a package payload using the universal premise of existential congruence.
module DHCore.Dep.Preserve.Package (PackageView (..), transportScoped (..), transportPackageValue (..), pushedPackageTypingOpen (..), pushedPackageTyping (..), transportFunFlag (..), transportApplied (..), transportNewRep (..)) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Complete (rClosedAllSameKind)
import DHCore.Dep.Context (Insert (..))
import DHCore.Dep.Eq (eqKind (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Lemmas (shiftShiftTy, substShiftTy (..))
import DHCore.Dep.Meta (kindedCanon, unreflectTyping)
import DHCore.Dep.Rel (relWkKind, relWkRCo)
import DHCore.Dep.Roles (HasLeastRoles (..), inferLeastRoles)
import DHCore.Dep.Step (Value, pushedParts)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), kindSubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (rcoWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.Internal.Tuple (Tuple2)
import GHC.List (List)

{- | A closed package at the target schema. The two retained terms give
the witness and the suspended payload. Erasing the payload gives exactly
the erasure of the original expression.
-}
type PackageView :: Sig -> Kind -> Ty -> Expr -> Type
data PackageView sig k b original where
    PackageView ::
        Is w ->
        Is e ->
        HasKind sig [] w k ->
        HasType sig [] e (instTy b w) ->
        eraseTerm e :~: eraseTerm original ->
        PackageView sig k b original

-- | Cast the payload after checking the target schema at its new witness.
castPayload ::
    foreach (sig :: Sig) (k :: Kind) (b :: Ty) (w :: Ty) (e :: Expr) (co :: RCo) ->
    HasKind sig (EType k : []) b KType ->
    HasKind sig [] w k ->
    HasType sig [] e source ->
    RCoHas sig [] co source (instTy b w) ->
    PackageView sig k b e
castPayload sig k b w e co kb kw de dc =
    let resultKind = kindSubst sig Zero [EType k] [] (RANom (CoRefl unitBody)) (unreflect w) b (SZ (Is (EType k)) (HitType (Is w) kw)) kb
     in PackageView (Is w) (Is (ECastR e co)) kw (TyCastR de dc resultKind) Refl

{- Note [Transport through a scoped existential coercion]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The payload starts at the source schema instantiated with the actual
witness. At equal kinds, instantiate the forward universal coercion.
At different index or function kinds, instantiate its symmetric form
and reverse the result. This leaves the source endpoint at the original
witness. Only the target witness carries a cast.
-}

{- | Transport an actual witness and payload through the checked universal
premise of a representational existential congruence.
-}
transportScoped ::
    foreach (sig :: Sig) (k1 :: Kind) (k2 :: Kind) (b2 :: Ty) (co :: RCo) (w :: Ty) (e :: Expr) ->
    WfSig sig ->
    RCoHas sig [] co (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) ->
    HasKind sig [] (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) KType ->
    HasKind sig [] w k1 ->
    HasType sig [] e (instTy b1 w) ->
    PackageView sig k2 b2 e
transportScoped sig k1 k2 b2 co w e ws dc (KAll _ wk kb) kw de = case eqKind k1 k2 of
    Just Refl -> castPayload sig k2 b2 w e (RCoInst co w) kb kw de (RCInst dc kw)
    Nothing -> case inferLeastRoles sig ws of
        HasLeastRoles rt lr -> case rClosedAllSameKind sig rt co ws lr dc of
            SKType -> castPayload sig KType b2 w e (RCoInst co w) kb kw de (RCInst dc kw)
            SKUnboxed -> case wk of {}
            SKTy ->
                let rev = RCoSym co
                    w2 = TTm (ECast (unreflect w) (CoSym (CoKindDom (KCoAllDom rev))))
                    kw2 = KTm (castIndex wk (unreflectTyping [] w kw) (CSym (CKindDom (KCAllDom (RCSym dc))))) Refl
                 in castPayload sig k2 b2 w2 e (RCoSym (RCoInstK rev w)) kb kw2 de (RCSym (RCInstK (RCSym dc) kw))
            SKFun ->
                let rev = RCoSym co
                 in castPayload sig k2 b2 (TCast w (KCoSym (KCoAllDom rev))) e (RCoSym (RCoInstArr rev w)) kb (KCast SHKFun kw (KCSym (KCAllDom (RCSym dc)))) de (RCSym (RCInstArr SHKFun (RCSym dc) kw))
            SKCoFun ->
                let rev = RCoSym co
                 in castPayload sig k2 b2 (TCast w (KCoSym (KCoAllDom rev))) e (RCoSym (RCoInstArr rev w)) kb (KCast SHKCoFun kw (KCSym (KCAllDom (RCSym dc)))) de (RCSym (RCInstArr SHKCoFun (RCSym dc) kw))

{- | Transport an unchanged lifted payload when a nominal coercion changes
the matchability of the witness function kind.
-}
transportFunFlag ::
    foreach (sig :: Sig) (m1 :: Ty) (m2 :: Ty) (flagCo :: Co) (a :: Kind) (b :: Kind) (r :: Ty) (w :: Ty) (e :: Expr) ->
    WfSig sig ->
    CoHas sig [] flagCo m1 m2 ->
    HasKind sig [] r KType ->
    HasKind sig [] (TAll ModeP (TTm (EMatch Unmatchable)) (KFun m1 a b) (shiftTy Zero r)) KType ->
    HasKind sig [] (TAll ModeP (TTm (EMatch Unmatchable)) (KFun m2 a b) (shiftTy Zero r)) KType ->
    HasKind sig [] w (KFun m1 a b) ->
    HasType sig [] e r ->
    PackageView sig (KFun m2 a b) (shiftTy Zero r) e
transportFunFlag sig m1 m2 flagCo a b r w e ws df _ (KAll kmf wk1@(WfKFun km1 wka wkb trk) kb1) kh@(KAll _ wk2@(WfKFun km2 _ _ _) _) kw de =
    let kco = KCoFunK flagCo (KCoRefl a) (KCoRefl b)
        dkco = KCFun (sameKindTagRefl a) df km1 km2 (KCRefl wka) wka wka wkb wkb trk trk (KCRefl wkb)
        co = CoAllD ModeP (CoRefl (TTm (EMatch Unmatchable))) kco (CoRefl (shiftTy Zero r))
     in case substShiftTy Zero (typeRepl w) r of
            Refl -> case shiftShiftTy (LEZero :: LE Zero Zero) r of
                Refl -> case substShiftTy Zero (typeRepl (castKindVar (KFun m1 a b) kco)) (shiftTy Zero r) of
                    Refl ->
                        transportScoped
                            sig
                            (KFun m1 a b)
                            (KFun m2 a b)
                            (shiftTy Zero r)
                            (RCoSub co)
                            w
                            e
                            ws
                            (RCSub (CAllD SKFun (CRefl kmf) kmf kmf dkco wk1 wk2 kb1 kb1 (CRefl kb1)))
                            kh
                            kw
                            de

{- | Transport a payload whose schema applies the witness to an outer argument.
The function can change representationally. Its argument changes nominally.
-}
transportApplied ::
    foreach (w2 :: Ty) (x2 :: Ty) (e :: Expr) (fco :: RCo) (aco :: Co) ->
    HasKind sig [] w2 k2 ->
    RCoHas sig [] fco w1 w2 ->
    CoHas sig [] aco x1 x2 ->
    HasKind sig [] (TApp w1 x1) KType ->
    HasKind sig [] (TApp w2 x2) KType ->
    HasType sig [] e (TApp w1 x1) ->
    PackageView sig k2 (TApp (TVar Zero) (shiftTy Zero x2)) e
transportApplied w2 x2 e fco aco kw2 df da kl kh de = case kindedCanon w2 kw2 of
    Refl -> case substShiftTy Zero (typeRepl w2) x2 of
        Refl -> PackageView (Is w2) (Is (ECastR e (RCoApp fco aco))) kw2 (TyCastR de (RCApp df da kl kh) kh) Refl

{- | Wrap the source package through the symmetric newtype axiom, change
the parameter by congruence, and use the forward target axiom.
-}
type NewParamPath :: Nat -> Ty -> Ty -> RCo -> RCo
type NewParamPath n s1 s2 param = RCoTrans (RCoSym (RCoNew n [s1])) (RCoTrans (RCoCon n [RARep param]) (RCoNew n [s2]))

{- | Transport through a newtype @N s = exists a. F s a@. Both arguments
of @F@ and the parameter of @N@ have representational role. The result
includes the coercion through @N@ and a suspended payload at the target
schema. The parameter proof is weakened under the existential binder.
-}
transportNewRep ::
    foreach (sig :: Sig) (n :: Nat) (f :: Nat) (flag :: ExistsFlag) (s1 :: Ty) (s2 :: Ty) (param :: RCo) (w :: Ty) (e :: Expr) ->
    WfSig sig ->
    RolesSig sig rt ->
    Lookup rt n [RRep] ->
    Lookup rt f [RRep, RRep] ->
    Lookup sig n (MkNewDecl [KType] (TExists flag KType (tConApp f [TVar (Succ Zero), TVar Zero]))) ->
    HasKind sig [] s1 KType ->
    HasKind sig [] s2 KType ->
    RCoHas sig [] param s1 s2 ->
    HasKind sig [] (TAll ModeP (TTm (EMatch Unmatchable)) KType (tConApp f [shiftTy Zero s2, TVar Zero])) KType ->
    HasKind sig [EType KType] (tConApp f [shiftTy Zero s1, TVar Zero]) KType ->
    HasKind sig [EType KType] (tConApp f [shiftTy Zero s2, TVar Zero]) KType ->
    HasKind sig [] w KType ->
    HasType sig [] e (instTy (tConApp f [shiftTy Zero s1, TVar Zero]) w) ->
    Tuple2
        ( RCoHas
            sig
            []
            (NewParamPath n s1 s2 param)
            (TExists flag KType (tConApp f [shiftTy Zero s1, TVar Zero]))
            (TExists flag KType (tConApp f [shiftTy Zero s2, TVar Zero]))
        )
        ( PackageView
            sig
            KType
            (tConApp f [shiftTy Zero s2, TVar Zero])
            (ECastR (EPack (TExists flag KType (tConApp f [shiftTy Zero s1, TVar Zero])) w e) (NewParamPath n s1 s2 param))
        )
transportNewRep sig n f _ s1 s2 param w e ws rs ln lf decl k1 k2 dc target kb1 kb2 kw payload =
    let path =
            RCTrans
                (RCSym (RCNew decl (KArgsCons k1 KArgsNil)))
                (RCTrans (RCCon rs ln (RCoArgsRep dc RCoArgsNil) (KApp (KCon decl) k1 TRKType) (KApp (KCon decl) k2 TRKType)) (RCNew decl (KArgsCons k2 KArgsNil)))
        scoped = RCoAll ModeP (TTm (EMatch Unmatchable)) KType (RCoCon f [RARep (shiftRCo Zero param), RARep (RCoRefl (TVar Zero))])
        scopedProof =
            RCAll
                (KTm TyMatch Refl)
                WfKType
                ( RCCon
                    rs
                    lf
                    (RCoArgsRep (rcoWk sig Zero [] param InsZ dc) (RCoArgsRep (RCRefl (KVarT EHere)) RCoArgsNil))
                    kb1
                    kb2
                )
     in case transportScoped sig KType KType (tConApp f [shiftTy Zero s2, TVar Zero]) scoped w e ws scopedProof target kw payload of
            PackageView witness suspended kw2 de2 same -> (path, PackageView witness suspended kw2 de2 same)

-- | At a coercion-free package WHNF, convert the known witness with the marker.
knownPackWitnessOpen ::
    foreach (g :: List Entry) (k2 :: Kind) (w :: Ty) (co :: RCo) ->
    WfKind sig g k2 ->
    SameKindTag k1 k2 ->
    HasKind sig g w k1 ->
    RCoHas sig g co (PackMarker k1) (PackMarker k2) ->
    HasKind sig g (adjustPackWitness k2 w co) k2
knownPackWitnessOpen _ KType _ _ _ SKType kw _ = kw
knownPackWitnessOpen _ (KUnboxed _) _ _ wk _ _ _ = case wk of {}
knownPackWitnessOpen g (KTy _) w _ wk SKTy kw dc =
    let wkRel = case wk of
            WfKPrimIndex -> WfKPrimIndex
            WfKTy ka -> WfKTy (relWkKind g ka)
     in KTm (castIndex wkRel (unreflectTyping g w kw) (CKindDom (KCAllDom (relWkRCo g dc)))) Refl
knownPackWitnessOpen _ (KFun _ _ _) _ _ _ SKFun kw dc = KCast SHKFun kw (KCAllDom dc)
knownPackWitnessOpen _ (KCoFun _ _ _) _ _ _ SKCoFun kw dc = KCast SHKCoFun kw (KCAllDom dc)

{- | Open a cast of a concrete package WHNF at the target of an arbitrary
closed representational coercion. Each suspended payload erases to the
original expression. Its witness is the source witness with a kind cast.
-}
transportPackageValue ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k1 :: Kind) (b1 :: Ty) (k2 :: Kind) (b2 :: Ty) (w :: Ty) (e :: Expr) (co :: RCo) ->
    WfSig sig ->
    Value sig [] e ->
    HasType sig [] (EPack (TExists f k1 b1) w e) (TExists f k1 b1) ->
    HasKind sig [] (TExists h k2 b2) KType ->
    RCoHas sig [] co (TExists f k1 b1) (TExists h k2 b2) ->
    PackageView sig k2 b2 (ECastR (EPack (TExists f k1 b1) w e) co)
transportPackageValue sig f k1 b1 k2 b2 w e co ws v dp target dc =
    case pushedParts f k1 b1 k2 b2 w e co of
        Is2 w2 e2 -> case pushedPackageTyping sig f k1 b1 k2 b2 w e co ws v dp target dc of
            (kw2, de2) -> PackageView (Is w2) (Is e2) kw2 de2 Refl

-- | Recover the precise witness and payload produced by a package cast step in any context @g@.
pushedPackageTypingOpen ::
    foreach (sig :: Sig) (g :: List Entry) (f :: ExistsFlag) (k1 :: Kind) (b1 :: Ty) (k2 :: Kind) (b2 :: Ty) (w :: Ty) (e :: Expr) (co :: RCo) ->
    Value sig g e ->
    SameKindTag k1 k2 ->
    HasType sig g (EPack (TExists f k1 b1) w e) (TExists f k1 b1) ->
    HasKind sig g (TExists h k2 b2) KType ->
    RCoHas sig g co (TExists f k1 b1) (TExists h k2 b2) ->
    Tuple2 (HasKind sig g (PushedWitness f k1 b1 k2 w e co) k2) (HasType sig g (PushedPayload f k1 b1 k2 b2 w e co) (instTy b2 (PushedWitness f k1 b1 k2 w e co)))
pushedPackageTypingOpen sig g f k1 b1 k2 b2 w e co v tags dp@(TyPack _ kw de) target@(KExists wk kb) dc =
    let pkg = EPack (TExists f k1 b1) w e
        marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
        dm = RCPackKind v dp target dc
        w2 = adjustPackWitness k2 w marker
        kw2 = knownPackWitnessOpen g k2 w marker wk tags kw dm
        kr = kindSubst sig Zero (EType k2 : g) g (RANom (CoRefl unitBody)) (unreflect w2) b2 (SZ (Is (EType k2)) (HitType (Is w2) kw2)) kb
     in (kw2, TyCastR de (RCPackField v dp target dc) kr)

-- | Recover the precise witness and payload produced by a closed package cast step.
pushedPackageTyping ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k1 :: Kind) (b1 :: Ty) (k2 :: Kind) (b2 :: Ty) (w :: Ty) (e :: Expr) (co :: RCo) ->
    WfSig sig ->
    Value sig [] e ->
    HasType sig [] (EPack (TExists f k1 b1) w e) (TExists f k1 b1) ->
    HasKind sig [] (TExists h k2 b2) KType ->
    RCoHas sig [] co (TExists f k1 b1) (TExists h k2 b2) ->
    Tuple2 (HasKind sig [] (PushedWitness f k1 b1 k2 w e co) k2) (HasType sig [] (PushedPayload f k1 b1 k2 b2 w e co) (instTy b2 (PushedWitness f k1 b1 k2 w e co)))
pushedPackageTyping sig f k1 b1 k2 b2 w e co ws v dp target dc =
    let pkg = EPack (TExists f k1 b1) w e
        marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
        dm = RCPackKind v dp target dc
     in case inferLeastRoles sig ws of
            HasLeastRoles rt lr ->
                let tags = rClosedAllSameKind sig rt marker ws lr dm
                 in pushedPackageTypingOpen sig [] f k1 b1 k2 b2 w e co v tags dp target dc
