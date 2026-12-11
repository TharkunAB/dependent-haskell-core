{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Semantic substitution through the lambdas after a retained argument.
module DHCore.Dep.Logical.Open.FixNatRTel (
    retTelO,
    retInvBase,
    skelsR (..),
    skelArrsR,
    retPiCod,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNat (appSL (..), arrDomKind, arrsTy (..), lamsLen (..), shiftLamBs (..), skArrs (..), skel0Arr, telCtx (..), telLift (..))
import DHCore.Dep.Logical.FixNatAct (actTyAtTCon)
import DHCore.Dep.Logical.FixNatSyntax (LamB (..))
import DHCore.Dep.Logical.NbE (DummyK, LogicalTypeHit (..), SubList (..), lenEntries (..), tConAppAbsurd)
import DHCore.Dep.Logical.Open.FixNat (wkTyAtTCon)
import DHCore.Dep.Logical.Open.FixNatFund (InvRes (..), TelInvAt, invStepAt)
import DHCore.Dep.Logical.Open.FixNatN (dropTyF, lenWkSL, wkRArgAtK, wkSLApp)
import DHCore.Dep.Logical.Open.FixNatR (RetTelRedO (..))
import DHCore.Dep.Logical.Open.FundBase (logicalRuntimeSubstList, semSubExt, worldHere)
import DHCore.Dep.Logical.Open.FundTerm (arrCodRuntime)
import DHCore.Dep.Logical.Open.Mono (skelWkRuntime)
import DHCore.Dep.Logical.Open.Relation (Red1O (..), World (..), worldNoTypeVar, worldOk, worldTarget, worldWk)
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub, semSubToSubOk, wkActTy, wkSL (..))
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), SkelTy, skel0 (..), skelSubstIndex)
import DHCore.Dep.Logical.SubAction (actTyAt (..), lenSL (..))
import DHCore.Dep.Logical.SubActionCon (actTyAtArr, actTyAtPrim)
import DHCore.Dep.Logical.SubstCompose (actKindType, logicalKindSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalKind (..), LogicalRuntimeType (..))
import DHCore.Dep.Logical.Wk (Wk (..), WkOk (..), wkEAt (..), wkTyAt (..))
import DHCore.Dep.Logical.WkCommute (wkEntryAtRet, wkEntryAtTerm)
import DHCore.Dep.Logical.WkInst (skelWkOk)
import DHCore.Dep.Logical.WkTyping (logicalKindWkOk, logicalRuntimeWkOk)
import DHCore.Dep.Sig (RoleTable, Sig)
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), TermMode (..), Ty (..), shiftTyN (..))
import DHCore.Dep.Typing (Entry (..), RolesSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Dependent.Properties (plusZero)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The telescope's other premises under a change of world.
type RetMoveO :: Sig -> (List Entry -> Expr -> Expr -> SubList -> Type) -> Type
type RetMoveO sig carry =
    forall g2 w.
    foreach (g1 :: List Entry) (u :: Expr) (f :: Expr) (sl :: SubList) ->
    World sig w g2 g1 ->
    carry g1 u f sl ->
    carry g2 (wkEAt w Zero u) (wkEAt w Zero f) (wkSL w sl)

{- | The result skeleton in the actual scrutinee substitution equals the
skeleton computed with the scrutinee still bound.
-}
retInvBase ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (d :: Nat) (u :: Expr) ->
    World sig w g1 gt ->
    SemSub sig rt gt sl g ->
    SemSub sig rt g1 (SLCons DummyK u (wkSL w sl)) (ERet (TCon d) : g) ->
    forall t.
    Is t ->
    LogicalRuntimeType sig (ERet (TCon d) : g) L0 t ->
    InvRes
        sig
        rt
        g1
        (actTyAt (lenEntries g1) Zero (SLCons DummyK u (wkSL w sl)) t)
        (actTyAt (lenEntries gt) (Succ Zero) sl t)
retInvBase sig rt rsig gt g sl d u wd ss ss1 (Is t) kt = case wd of
    World we _ _ _ -> case worldWk wd of
        Is w -> case worldTarget gt wd of
            Is g1 ->
                case logicalRuntimeSubstList
                    sig
                    g1
                    (ERet (TCon d) : g)
                    (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u (wkSL w sl))
                    []
                    t
                    (semSubToSubOk ss1)
                    kt of
                    k1 -> case kt of
                        LPrimitiveResult -> case t of
                            TPrim p -> case actTyAtPrim (lenEntries gt) (Succ Zero) sl p of
                                Refl -> case actTyAtPrim (lenEntries g1) (Succ Zero) (wkSL w sl) p of
                                    Refl -> InvRes k1 Refl
                        LLiftedResult kt0 -> case actTyAtTCon (lenEntries gt) Zero sl d of
                            Refl -> case actKindType (lenEntries gt) (Succ Zero) sl of
                                Refl -> case wkTyAtTCon w Zero d of
                                    Refl ->
                                        let k0 = logicalKindSubstList sig gt g sl [ERet (TCon d)] t (semSubToSubOk ss) kt0
                                         in case wkEntryAtRet @Zero @(TCon d) w of
                                                Refl ->
                                                    case skelWkOk
                                                        sig
                                                        rt
                                                        rsig
                                                        (WkLift w)
                                                        (ERet (TCon d) : gt)
                                                        (actTyAt (lenEntries gt) (Succ Zero) sl t)
                                                        (WkOkLift (worldOk wd))
                                                        (NTVRet (worldNoTypeVar wd))
                                                        k0 of
                                                        Refl -> case skelSubstIndex
                                                            sig
                                                            rt
                                                            rsig
                                                            u
                                                            (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl t))
                                                            (NTVRet (worldNoTypeVar wd))
                                                            ( logicalKindWkOk
                                                                sig
                                                                (WkLift w)
                                                                (ERet (TCon d) : gt)
                                                                (actTyAt (lenEntries gt) (Succ Zero) sl t)
                                                                (WkOkLift (worldOk wd))
                                                                k0
                                                            ) of
                                                            Refl -> case wkActTy gt (Succ Zero) sl t we of
                                                                Refl -> InvRes k1 Refl

{- | Carry the typed list without the fixed point, then give the leaf the
typing of the unfolded case under the list that includes the fixed point.
-}
retTelO ::
    forall (carry :: List Entry -> Expr -> Expr -> SubList -> Type).
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (gt :: List Entry) (root :: SubList) (skB :: SkelTy) (cas :: Expr) ->
    foreach (cbs :: List LamB) (rB :: Ty) (gp :: List Entry) (g1 :: List Entry) (ys :: SubList) (u :: Expr) (f :: Expr) (sl :: SubList) ->
    LogicalRuntimeType sig g L0 (arrsTy cbs rB) ->
    World sig WkId g1 g1 ->
    TelInvAt sig rt g gt (Succ Zero) root g1 (appSL ys (SLCons DummyK u sl)) (lenSL ys) ->
    SemSub sig rt g1 (appSL ys (SLCons DummyK u sl)) gp ->
    carry g1 u f sl ->
    RetMoveO sig carry ->
    ( foreach (g2 :: List Entry) (ys2 :: SubList) (u2 :: Expr) (f2 :: Expr) (sl2 :: SubList) ->
      lamsLen (lenSL ys) cbs :~: lenSL ys2 ->
      World sig WkId g2 g2 ->
      TelInvAt sig rt g gt (Succ Zero) root g2 (appSL ys2 (SLCons DummyK u2 sl2)) (lenSL ys2) ->
      SemSub sig rt g2 (appSL ys2 (SLCons DummyK u2 sl2)) (telCtx (telLift (lenSL ys) cbs) gp) ->
      carry g2 u2 f2 sl2 ->
      RetTelRedO sig rt [] [] skB g2 (appSL ys2 (SLCons DummyK u2 (SLCons DummyK f2 sl2))) cas
    ) ->
    RetTelRedO
        sig
        rt
        (shiftLamBs (Succ (lenSL ys)) (telLift (lenSL ys) cbs))
        (skelsR sig rt (lenEntries gt) root cbs)
        skB
        g1
        (appSL ys (SLCons DummyK u (SLCons DummyK f sl)))
        cas
retTelO _ _ _ _ _ _ _ _ [] _ _ g1 ys u f sl _ wd inv ss c _ leaf = leaf g1 ys u f sl Refl wd inv ss c
retTelO sig rt rsig g gt root skB cas (MkLamB _ _ a : cbs) rB gp g1 ys u f sl karr _ inv ss c move leaf =
    RTROCons
        ( \wd iu@(Is v) dv rv -> case wd of
            World we _ _ _ -> case worldWk wd of
                Is w -> case worldTarget g1 wd of
                    Is g2 -> case Is (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) of
                        Is k -> case Is (appSL ys (SLCons k u sl)) of
                            Is now -> case wkSLApp w ys (SLCons k u (SLCons k f sl)) of
                                Refl -> case wkSLApp w ys (SLCons k u sl) of
                                    Refl -> case wkRArgAtK w Zero of
                                        Refl -> case lenWkSL w ys of
                                            Refl -> case plusZero (Succ (lenSL ys)) of
                                                Refl -> case dropTyF (lenEntries g2) Zero (wkSL w ys) k (wkEAt w Zero u) k (wkEAt w Zero f) (wkSL w sl) (shiftTyN (lenSL ys) a) of
                                                    Refl -> case inv (Is a) (LLiftedResult (arrDomKind karr)) of
                                                        InvRes ka eq -> case wkActTy g1 Zero now (shiftTyN (lenSL ys) a) we of
                                                            Refl -> case wkEntryAtTerm @Zero @(actTyAt (lenEntries g1) Zero now (shiftTyN (lenSL ys) a)) w of
                                                                Refl -> case skelWkRuntime sig rt rsig w g1 (actTyAt (lenEntries g1) Zero now (shiftTyN (lenSL ys) a)) wd ka of
                                                                    Refl -> case eq of
                                                                        Refl ->
                                                                            retTelO
                                                                                sig
                                                                                rt
                                                                                rsig
                                                                                g
                                                                                gt
                                                                                root
                                                                                skB
                                                                                cas
                                                                                cbs
                                                                                rB
                                                                                (ETerm (shiftTyN (lenSL ys) a) : gp)
                                                                                g2
                                                                                (SLCons k v (wkSL w ys))
                                                                                (wkEAt w Zero u)
                                                                                (wkEAt w Zero f)
                                                                                (wkSL w sl)
                                                                                (arrCodRuntime karr)
                                                                                (worldHere wd)
                                                                                (invStepAt sig rt rsig gt (Succ Zero) root g1 now (lenSL ys) k v wd inv)
                                                                                ( semSubExt
                                                                                    sig
                                                                                    rt
                                                                                    rsig
                                                                                    g1
                                                                                    gp
                                                                                    now
                                                                                    (ETerm (shiftTyN (lenSL ys) a))
                                                                                    wd
                                                                                    ss
                                                                                    ( SemHitO
                                                                                        (HitTerm iu dv)
                                                                                        LTHTerm
                                                                                        ( SPTerm
                                                                                            ( R1Base
                                                                                                (logicalRuntimeWkOk sig w g1 (actTyAt (lenEntries g1) Zero now (shiftTyN (lenSL ys) a)) (worldOk wd) ka)
                                                                                                rv
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                )
                                                                                (move g1 u f sl wd c)
                                                                                move
                                                                                ( \g3 ys3 u3 f3 sl3 eqLen wd3 inv3 ss3 c3 ->
                                                                                    leaf g3 ys3 u3 f3 sl3 eqLen wd3 inv3 ss3 c3
                                                                                )
        )

-- | The skeletons of the trailing arguments with the retained index protected.
skelsR :: Sig -> RoleTable -> Nat -> SubList -> List LamB -> List SkelTy
skelsR _ _ _ _ [] = []
skelsR sig rt n sl (MkLamB _ _ a : bs) = skel0 sig rt (actTyAt n (Succ Zero) sl a) : skelsR sig rt n sl bs

-- | The skeleton of the codomain of the retained fixed point.
skelArrsR ::
    foreach (sig :: Sig) (rt :: RoleTable) (n :: Nat) (sl :: SubList) (cbs :: List LamB) (rB :: Ty) ->
    skel0 sig rt (actTyAt n (Succ Zero) sl (arrsTy cbs rB))
        :~: skArrs (skelsR sig rt n sl cbs) (skel0 sig rt (actTyAt n (Succ Zero) sl rB))
skelArrsR _ _ _ _ [] _ = Refl
skelArrsR sig rt n sl (MkLamB tm mp a : cbs) rB =
    case actTyAtArr n (Succ Zero) sl tm (TTm (EMatch Unmatchable)) mp a (arrsTy cbs rB) of
        Refl -> case skel0Arr
            sig
            rt
            tm
            (actTyAt n (Succ Zero) sl (TTm (EMatch Unmatchable)))
            (actTyAt n (Succ Zero) sl mp)
            (actTyAt n (Succ Zero) sl a)
            (actTyAt n (Succ Zero) sl (arrsTy cbs rB)) of
            Refl -> case skelArrsR sig rt n sl cbs rB of Refl -> Refl

-- | Invert logical kinding of a retained function.
retPiCod :: LogicalKind sig g L0 (TPi tm vis mp a b) KType -> LogicalKind sig (ERet a : g) L0 b KType
retPiCod (LKPi _ _ _ kb) = kb
retPiCod (LKConApp (Is d) (Is ts) _ _) = tConAppAbsurd d ts Refl
