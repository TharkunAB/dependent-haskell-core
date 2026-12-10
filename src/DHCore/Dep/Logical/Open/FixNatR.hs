{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Open reducibility of retained fixed points through a telescope.
module DHCore.Dep.Logical.Open.FixNatR (
    RetTelRedO (..),
    ZeroTelRO,
    SuccTelRO,
    NeutralTelRO,
    fixNatRedRO,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNat (natCodes, skArrs (..))
import DHCore.Dep.Logical.FixNatAct (actEAtFix, actTyAtTCon)
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), NatDecl, lamsE (..), lamsLen (..), natCaseR (..), natFixR (..), shiftLamBs (..))
import DHCore.Dep.Logical.NbE (DummyK, SubList (..), lenEntries (..))
import DHCore.Dep.Logical.Neutral (NeReach)
import DHCore.Dep.Logical.Open.FixNat (natIndO)
import DHCore.Dep.Logical.Open.FixNatN (wkRArgAtK)
import DHCore.Dep.Logical.Open.Regularity (appLamRArg)
import DHCore.Dep.Logical.Open.Relation (ArrValO (..), Red0O, RedArrO (..), World (..), red0Expand, worldNoCoer, worldOk, worldTarget, worldWk)
import DHCore.Dep.Logical.Open.SemSub (wkActE, wkActTy, wkSL (..))
import DHCore.Dep.Logical.Open.Steps (CastStack (..), ncsSingle)
import DHCore.Dep.Logical.Skeleton (SkelTy (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtLam, actEAtLamR, actTyAtPi)
import DHCore.Dep.Logical.Wk (Wk, wkEAt (..))
import DHCore.Dep.Logical.WkTyping (hasTypeWkOk)
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Sig (Lookup, RoleTable, Sig)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), RetVis, SlotTag (..), TermMode (..), Ty (..), instTm (..))
import DHCore.Dep.Typing (Entry, HasType (..), Star (..), Step (..), StepsTo, WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Open counterpart of the typed telescope relation for a retained case.
type RetTelRedO :: Sig -> RoleTable -> List LamB -> List SkelTy -> SkelTy -> List Entry -> SubList -> Expr -> Type
data RetTelRedO sig rt bs sks skB g sl e where
    RTROLeaf ::
        (forall a. HasType sig g (actEAt (lenEntries g) Zero sl e) a -> Red0O sig rt skB g (actEAt (lenEntries g) Zero sl e)) ->
        RetTelRedO sig rt [] [] skB g sl e
    RTROCons ::
        ( forall (w :: Wk) (g' :: List Entry) (u :: Expr).
          World sig w g' g ->
          Is u ->
          HasType sig g' u (actTyAt (lenEntries g') Zero (wkSL w sl) a) ->
          Red0O sig rt sk g' u ->
          RetTelRedO sig rt bs sks skB g' (SLCons DummyK u (wkSL w sl)) e
        ) ->
        RetTelRedO sig rt (MkLamB tm mp a : bs) (sk : sks) skB g sl e

-- | The telescope at a scrutinee that reaches zero, in any target world.
type ZeroTelRO :: Sig -> RoleTable -> Nat -> List LamB -> List SkelTy -> SkelTy -> List Entry -> SubList -> Expr -> Expr -> Type
type ZeroTelRO sig rt d bs sks skB g sl f cas =
    forall (w :: Wk) (g' :: List Entry) (u :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
    World sig w g' g ->
    Is u ->
    HasType sig g' u (TCon d) ->
    Red0O sig rt (SKCon d []) g' u ->
    StepsTo sig g' u (ECon d Zero ts [] xs kos []) ->
    RetTelRedO sig rt bs sks skB g' (SLCons DummyK u (SLCons DummyK (actEAt (lenEntries g') Zero (wkSL w sl) f) (wkSL w sl))) cas

{- | The telescope at a successor. The hypothesis has the function's
retained codomain instantiated with the actual predecessor.
-}
type SuccTelRO :: Sig -> RoleTable -> Nat -> List LamB -> List SkelTy -> SkelTy -> List Entry -> SubList -> Ty -> Expr -> Expr -> Type
type SuccTelRO sig rt d bs sks skB g sl b f cas =
    forall (w :: Wk) (g' :: List Entry) (u :: Expr) (p :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
    World sig w g' g ->
    Is u ->
    HasType sig g' u (TCon d) ->
    Red0O sig rt (SKCon d []) g' u ->
    Is p ->
    HasType sig g' p (TCon d) ->
    Red0O sig rt (SKCon d []) g' p ->
    HasType sig g' (EApp (actEAt (lenEntries g') Zero (wkSL w sl) f) p) (instTm (actTyAt (lenEntries g') (Succ Zero) (wkSL w sl) b) p) ->
    Red0O sig rt (skArrs sks skB) g' (EApp (actEAt (lenEntries g') Zero (wkSL w sl) f) p) ->
    StepsTo sig g' u (ECon d (Succ Zero) ts [TagTm] xs kos [p]) ->
    RetTelRedO sig rt bs sks skB g' (SLCons DummyK u (SLCons DummyK (actEAt (lenEntries g') Zero (wkSL w sl) f) (wkSL w sl))) cas

{- | The telescope at a neutral scrutinee. Its leaf reflects a stuck
retained case; the semantic induction does not recur at this leaf.
-}
type NeutralTelRO :: Sig -> RoleTable -> Nat -> List LamB -> List SkelTy -> SkelTy -> List Entry -> SubList -> Expr -> Expr -> Type
type NeutralTelRO sig rt d bs sks skB g sl f cas =
    forall (w :: Wk) (g' :: List Entry) (u :: Expr).
    World sig w g' g ->
    Is u ->
    HasType sig g' u (TCon d) ->
    Red0O sig rt (SKCon d []) g' u ->
    NeReach sig g' u ->
    RetTelRedO sig rt bs sks skB g' (SLCons DummyK u (SLCons DummyK (actEAt (lenEntries g') Zero (wkSL w sl) f) (wkSL w sl))) cas

{- | Reduce a telescope application, carrying the case typing through its
beta steps. Each argument can arrive at an extended world.
-}
retLamsRedO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (bs :: List LamB) (sks :: List SkelTy) (skB :: SkelTy) (g :: List Entry) (sl :: SubList) (body :: Expr) ->
    HasType sig g (actEAt (lenEntries g) Zero sl (lamsE bs body)) a ->
    RetTelRedO sig rt bs sks skB g sl body ->
    Red0O sig rt (skArrs sks skB) g (actEAt (lenEntries g) Zero sl (lamsE bs body))
retLamsRedO _ _ _ [] _ _ _ _ _ dBody (RTROLeaf h) = h dBody
retLamsRedO sig rt ws (MkLamB tm mp a : bs) (_ : sks) skB g sl body _ (RTROCons h) =
    case actEAtLam (lenEntries g) Zero sl tm mp a (lamsE bs body) of
        Refl -> case Is (ELam tm (actTyAt (lenEntries g) Zero sl mp) (actTyAt (lenEntries g) Zero sl a) (actEAt (lenEntries g) (Succ Zero) sl (lamsE bs body))) of
            Is lam ->
                RedArrO
                    (Is lam)
                    (AVBareLam (Is tm) (Is (actTyAt (lenEntries g) Zero sl mp)) (Is (actTyAt (lenEntries g) Zero sl a)) (Is (actEAt (lenEntries g) (Succ Zero) sl (lamsE bs body))) StarRefl)
                    ( \wd (Is u) dApp ru -> case wd of
                        World we _ _ _ -> case worldWk wd of
                            Is w -> case worldTarget g wd of
                                Is g' -> case wkActE g Zero sl (ELam tm mp a (lamsE bs body)) we of
                                    Refl -> case actEAtLam (lenEntries g') Zero (wkSL w sl) tm mp a (lamsE bs body) of
                                        Refl -> case dApp of
                                            TyAppR dLam _ -> case dLam of {}
                                            TyApp dLam du -> case dLam of
                                                TyLam _ _ _ _ ->
                                                    red0Expand
                                                        sig
                                                        rt
                                                        (skArrs sks skB)
                                                        (ncsSingle Refl SBeta)
                                                        ( retLamsRedO
                                                            sig
                                                            rt
                                                            ws
                                                            bs
                                                            sks
                                                            skB
                                                            g'
                                                            (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u (wkSL w sl))
                                                            body
                                                            (preserveOpen sig g' ws (EApp (actEAt (lenEntries g') Zero (wkSL w sl) (ELam tm mp a (lamsE bs body))) u) dApp SBeta)
                                                            (h wd (Is u) du ru)
                                                        )
                    )

{- | The retained fixed point is reducible under semantic substitution at
each world where the three telescope premises hold.
-}
fixNatRedRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (g :: List Entry) (sl :: SubList) ->
    foreach (a :: Ty) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (bs :: List LamB) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    foreach (tmA :: TermMode) (visA :: RetVis) (mpA :: Ty) (b :: Ty) (sks :: List SkelTy) (skB :: SkelTy) ->
    HasType sig g (actEAt (lenEntries g) Zero sl (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s)) (actTyAt (lenEntries g) Zero sl (TPi tmA visA mpA (TCon d) b)) ->
    ZeroTelRO sig rt d (shiftLamBs (Succ Zero) bs) sks skB g sl (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) ->
    SuccTelRO sig rt d (shiftLamBs (Succ Zero) bs) sks skB g sl b (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) ->
    NeutralTelRO sig rt d (shiftLamBs (Succ Zero) bs) sks skB g sl (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) ->
    Red0O sig rt (SKArr (SKCon d []) (skArrs sks skB)) g (actEAt (lenEntries g) Zero sl (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s))
fixNatRedRO sig rt ws d m lNat g sl a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s tmA visA mpA b sks skB dF hZ hS hN =
    case Is (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s) of
        Is f -> case Is (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) of
            Is cas -> case Is (shiftLamBs (Succ Zero) bs) of
                Is lbs -> case Is (ELamR tm vis mp (TCon d) (lamsE lbs cas)) of
                    Is rawLam -> case actEAtFix (lenEntries g) Zero sl a rawLam of
                        Refl -> case Is (actEAt (lenEntries g) Zero sl f) of
                            Is fix -> case actEAtLamR (lenEntries g) Zero (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) fix sl) tm vis mp (TCon d) (lamsE lbs cas) of
                                Refl -> case actTyAtTCon (lenEntries g) Zero (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) fix sl) d of
                                    Refl -> case Is (actTyAt (lenEntries g) Zero (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) fix sl) mp) of
                                        Is unfoldMult -> case Is (actEAt (lenEntries g) (Succ Zero) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) fix sl) (lamsE lbs cas)) of
                                            Is body ->
                                                RedArrO
                                                    (Is (ELamR tm vis unfoldMult (TCon d) body))
                                                    (AVBareLamR (Is tm) (Is vis) (Is unfoldMult) (Is (TCon d)) (Is body) (StarStep SFix StarRefl))
                                                    ( \wd (Is u) dApp ru -> case wd of
                                                        World we _ _ _ -> case worldWk wd of
                                                            Is w -> case worldTarget g wd of
                                                                Is g' -> case wkActE g Zero (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) fix sl) rawLam we of
                                                                    Refl -> case wkActE g Zero sl f we of
                                                                        Refl -> case wkRArgAtK w Zero of
                                                                            Refl -> case Is (wkSL w sl) of
                                                                                Is sl' -> case Is (actEAt (lenEntries g') Zero sl' f) of
                                                                                    Is fix' -> case actEAtFix (lenEntries g') Zero sl' a rawLam of
                                                                                        Refl -> case Is (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) fix' sl') of
                                                                                            Is unrolling -> case actEAtLamR (lenEntries g') Zero unrolling tm vis mp (TCon d) (lamsE lbs cas) of
                                                                                                Refl -> case actTyAtTCon (lenEntries g') Zero unrolling d of
                                                                                                    Refl -> case wkActTy g Zero sl (TPi tmA visA mpA (TCon d) b) we of
                                                                                                        Refl -> case actTyAtPi (lenEntries g') Zero sl' tmA visA mpA (TCon d) b of
                                                                                                            Refl -> case actTyAtTCon (lenEntries g') Zero sl' d of
                                                                                                                Refl -> case Is (actTyAt (lenEntries g') Zero unrolling mp) of
                                                                                                                    Is unfoldMult' -> case Is (actEAt (lenEntries g') (Succ Zero) unrolling (lamsE lbs cas)) of
                                                                                                                        Is body' -> case Is (ELamR tm vis unfoldMult' (TCon d) body') of
                                                                                                                            Is lam' ->
                                                                                                                                let dF' = hasTypeWkOk sig w g fix (worldOk wd) dF
                                                                                                                                    dLam = preserveOpen sig g' ws fix' dF' SFix
                                                                                                                                 in natIndO
                                                                                                                                        sig
                                                                                                                                        rt
                                                                                                                                        g'
                                                                                                                                        ws
                                                                                                                                        (worldNoCoer wd)
                                                                                                                                        d
                                                                                                                                        m
                                                                                                                                        lNat
                                                                                                                                        (natCodes sig rt d lNat)
                                                                                                                                        (skArrs sks skB)
                                                                                                                                        lam'
                                                                                                                                        ( \(Is u') tr du ru' ->
                                                                                                                                            red0Expand
                                                                                                                                                sig
                                                                                                                                                rt
                                                                                                                                                (skArrs sks skB)
                                                                                                                                                (ncsSingle Refl SBetaR)
                                                                                                                                                ( retLamsRedO
                                                                                                                                                    sig
                                                                                                                                                    rt
                                                                                                                                                    ws
                                                                                                                                                    lbs
                                                                                                                                                    sks
                                                                                                                                                    skB
                                                                                                                                                    g'
                                                                                                                                                    (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u' unrolling)
                                                                                                                                                    cas
                                                                                                                                                    (preserveOpen sig g' ws (EApp lam' u') (TyAppR dLam du) SBetaR)
                                                                                                                                                    (hZ wd (Is u') du ru' tr)
                                                                                                                                                )
                                                                                                                                        )
                                                                                                                                        ( \(Is u') (Is p) tr du dp ru' rp ih ->
                                                                                                                                            red0Expand
                                                                                                                                                sig
                                                                                                                                                rt
                                                                                                                                                (skArrs sks skB)
                                                                                                                                                (ncsSingle Refl SBetaR)
                                                                                                                                                ( retLamsRedO
                                                                                                                                                    sig
                                                                                                                                                    rt
                                                                                                                                                    ws
                                                                                                                                                    lbs
                                                                                                                                                    sks
                                                                                                                                                    skB
                                                                                                                                                    g'
                                                                                                                                                    (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u' unrolling)
                                                                                                                                                    cas
                                                                                                                                                    (preserveOpen sig g' ws (EApp lam' u') (TyAppR dLam du) SBetaR)
                                                                                                                                                    (hS wd (Is u') du ru' (Is p) dp rp (TyAppR dF' dp) (red0Expand sig rt (skArrs sks skB) (ncsSingle Refl (SAppL SFix)) ih) tr)
                                                                                                                                                )
                                                                                                                                        )
                                                                                                                                        ( \(Is u') du ru' ne ->
                                                                                                                                            red0Expand
                                                                                                                                                sig
                                                                                                                                                rt
                                                                                                                                                (skArrs sks skB)
                                                                                                                                                (ncsSingle Refl SBetaR)
                                                                                                                                                ( retLamsRedO
                                                                                                                                                    sig
                                                                                                                                                    rt
                                                                                                                                                    ws
                                                                                                                                                    lbs
                                                                                                                                                    sks
                                                                                                                                                    skB
                                                                                                                                                    g'
                                                                                                                                                    (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u' unrolling)
                                                                                                                                                    cas
                                                                                                                                                    (preserveOpen sig g' ws (EApp lam' u') (TyAppR dLam du) SBetaR)
                                                                                                                                                    (hN wd (Is u') du ru' ne)
                                                                                                                                                )
                                                                                                                                        )
                                                                                                                                        CSNone
                                                                                                                                        u
                                                                                                                                        (appLamRArg sig g' tm vis unfoldMult' (TCon d) body' dApp)
                                                                                                                                        ru
                                                    )
