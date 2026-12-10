{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Closed reducibility of retained fixed points through a telescope.
module DHCore.Dep.Logical.FixNatRClosed (
    RetTelRed (..),
    ZeroTelR,
    SuccTelR,
    fixNatRedR,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNat (natCodes, natInd, skArrs (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), NatDecl, lamsE (..), lamsLen (..), natCaseR (..), natFixR (..), shiftLamBs (..))
import DHCore.Dep.Logical.NbE (ArrVal (..), CastStack (..), ClosedSteps, DummyK, Red0, RedArr (..), SubList (..), appLamRArg, red0Expand)
import DHCore.Dep.Logical.Open.Steps (ncsSingle)
import DHCore.Dep.Logical.Skeleton (SkelTy (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtLam)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Sig (Lookup, RoleTable, Sig)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), RetVis, SlotTag (..), TermMode (..), Ty (..), instTm (..), substTy (..), termRepl (..), unitBody (..))
import DHCore.Dep.Typing (HasType (..), Star (..), Step (..), WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | The telescope of the unfolded fixed point. At each binder the
relation accepts an argument that is typed and reducible. At the leaf
the relation also needs the case typing, which supplies the starting
coercion before the scrutinee steps.
-}
type RetTelRed :: Sig -> RoleTable -> List LamB -> List SkelTy -> SkelTy -> SubList -> Expr -> Type
data RetTelRed sig rt bs sks skB sl e where
    RTRLeaf ::
        (forall a. HasType sig [] (actEAt Zero Zero sl e) a -> Red0 sig rt skB (actEAt Zero Zero sl e)) ->
        RetTelRed sig rt [] [] skB sl e
    RTRCons ::
        ( forall (u :: Expr).
          Is u ->
          HasType sig [] u (actTyAt Zero Zero sl a) ->
          Red0 sig rt sk u ->
          RetTelRed sig rt bs sks skB (SLCons DummyK u sl) e
        ) ->
        RetTelRed sig rt (MkLamB tm mp a : bs) (sk : sks) skB sl e

-- | The telescope at a scrutinee that reaches zero.
type ZeroTelR :: Sig -> RoleTable -> Nat -> List LamB -> List SkelTy -> SkelTy -> Expr -> Expr -> Type
type ZeroTelR sig rt d bs sks skB f cas =
    forall (w :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
    Is w ->
    HasType sig [] w (TCon d) ->
    Red0 sig rt (SKCon d []) w ->
    ClosedSteps sig w (ECon d Zero ts [] xs kos []) ->
    RetTelRed sig rt bs sks skB (SLCons DummyK w (SLCons DummyK f SLNil)) cas

{- | The telescope at a successor, with the result of the fixed point
at its predecessor as the induction hypothesis.
-}
type SuccTelR :: Sig -> RoleTable -> Nat -> List LamB -> List SkelTy -> SkelTy -> Ty -> Expr -> Expr -> Type
type SuccTelR sig rt d bs sks skB b f cas =
    forall (w :: Expr) (p :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
    Is w ->
    HasType sig [] w (TCon d) ->
    Red0 sig rt (SKCon d []) w ->
    Is p ->
    HasType sig [] p (TCon d) ->
    Red0 sig rt (SKCon d []) p ->
    HasType sig [] (EApp f p) (instTm b p) ->
    Red0 sig rt (skArrs sks skB) (EApp f p) ->
    ClosedSteps sig w (ECon d (Succ Zero) ts [TagTm] xs kos [p]) ->
    RetTelRed sig rt bs sks skB (SLCons DummyK w (SLCons DummyK f SLNil)) cas

{- | Build the reducibility proof through each ordinary lambda. Type
preservation gives the leaf its case typing after the beta steps.
-}
retLamsRed ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (bs :: List LamB) (sks :: List SkelTy) (skB :: SkelTy) (sl :: SubList) (body :: Expr) ->
    HasType sig [] (actEAt Zero Zero sl (lamsE bs body)) a ->
    RetTelRed sig rt bs sks skB sl body ->
    Red0 sig rt (skArrs sks skB) (actEAt Zero Zero sl (lamsE bs body))
retLamsRed _ _ _ [] _ _ _ _ dBody (RTRLeaf h) = h dBody
retLamsRed sig rt ws (MkLamB tm mp a : bs) (_ : sks) skB sl body _ (RTRCons h) =
    case actEAtLam Zero Zero sl tm mp a (lamsE bs body) of
        Refl -> case Is (ELam tm (actTyAt Zero Zero sl mp) (actTyAt Zero Zero sl a) (actEAt Zero (Succ Zero) sl (lamsE bs body))) of
            Is lam ->
                RedArr
                    (Is lam)
                    (AVBareLam (Is tm) (Is (actTyAt Zero Zero sl mp)) (Is (actTyAt Zero Zero sl a)) (Is (actEAt Zero (Succ Zero) sl (lamsE bs body))) StarRefl)
                    ( \(Is u) dApp ru -> case dApp of
                        TyAppR dLam _ -> case dLam of {}
                        TyApp dLam du -> case dLam of
                            TyLam _ _ _ _ ->
                                red0Expand
                                    sig
                                    rt
                                    (skArrs sks skB)
                                    (ncsSingle Refl SBeta)
                                    ( retLamsRed
                                        sig
                                        rt
                                        ws
                                        bs
                                        sks
                                        skB
                                        (SLCons (RANom (CoRefl unitBody)) u sl)
                                        body
                                        (preserve sig ws (EApp lam u) dApp SBeta)
                                        (h (Is u) du ru)
                                    )
                    )

{- | The closed fixed point is reducible when both case branches are
reducible through the lambdas after the retained recursion argument.
-}
fixNatRedR ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (a :: Ty) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (bs :: List LamB) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) (b :: Ty) (sks :: List SkelTy) (skB :: SkelTy) ->
    HasType sig [] (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s) (TPi tmA visA mpA (TCon d) b) ->
    ZeroTelR sig rt d (shiftLamBs (Succ Zero) bs) sks skB (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) ->
    SuccTelR sig rt d (shiftLamBs (Succ Zero) bs) sks skB b (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) ->
    Red0 sig rt (SKArr (SKCon d []) (skArrs sks skB)) (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s)
fixNatRedR sig rt ws d m lNat a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s _ sks skB dF hZ hS =
    case Is (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s) of
        Is f -> case shiftReflect Zero f of
            Refl -> case Is (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) of
                Is cas -> case Is (substTy Zero (termRepl f) mp) of
                    Is unfoldedMult -> case Is (actEAt Zero (Succ Zero) (SLCons (RANom (CoRefl unitBody)) f SLNil) (lamsE (shiftLamBs (Succ Zero) bs) cas)) of
                        Is body -> case Is (ELamR tm vis unfoldedMult (TCon d) body) of
                            Is lam ->
                                let dLam = preserve sig ws f dF SFix
                                 in RedArr
                                        (Is lam)
                                        (AVBareLamR (Is tm) (Is vis) (Is unfoldedMult) (Is (TCon d)) (Is body) (StarStep SFix StarRefl))
                                        ( \(Is u) dApp ru ->
                                            natInd
                                                sig
                                                rt
                                                ws
                                                d
                                                m
                                                lNat
                                                (natCodes sig rt d lNat)
                                                (skArrs sks skB)
                                                lam
                                                ( \(Is w) tr dw rw ->
                                                    red0Expand
                                                        sig
                                                        rt
                                                        (skArrs sks skB)
                                                        (ncsSingle Refl SBetaR)
                                                        ( retLamsRed
                                                            sig
                                                            rt
                                                            ws
                                                            (shiftLamBs (Succ Zero) bs)
                                                            sks
                                                            skB
                                                            (SLCons (RANom (CoRefl unitBody)) w (SLCons (RANom (CoRefl unitBody)) f SLNil))
                                                            cas
                                                            (preserve sig ws (EApp lam w) (TyAppR dLam dw) SBetaR)
                                                            (hZ (Is w) dw rw tr)
                                                        )
                                                )
                                                ( \(Is w) (Is p) tr dw dp rw rp ih ->
                                                    red0Expand
                                                        sig
                                                        rt
                                                        (skArrs sks skB)
                                                        (ncsSingle Refl SBetaR)
                                                        ( retLamsRed
                                                            sig
                                                            rt
                                                            ws
                                                            (shiftLamBs (Succ Zero) bs)
                                                            sks
                                                            skB
                                                            (SLCons (RANom (CoRefl unitBody)) w (SLCons (RANom (CoRefl unitBody)) f SLNil))
                                                            cas
                                                            (preserve sig ws (EApp lam w) (TyAppR dLam dw) SBetaR)
                                                            (hS (Is w) dw rw (Is p) dp rp (TyAppR dF dp) (red0Expand sig rt (skArrs sks skB) (ncsSingle Refl (SAppL SFix)) ih) tr)
                                                        )
                                                )
                                                CSNone
                                                u
                                                (appLamRArg sig tm vis unfoldedMult (TCon d) body dApp)
                                                ru
                                        )
