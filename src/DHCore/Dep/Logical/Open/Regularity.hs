{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The projection from Level 1 to Level 0 of the open relation of Slice
13b-3 (step 13b-3d). This module copies 'red1ToRed0' of Section 5 of
"DHCore.Dep.Logical.NbE" at a general context.

See Note [Projection to Level 0 at a context].
-}
module DHCore.Dep.Logical.Open.Regularity (
    tConAppAbsurd,
    appLamRArg,
    red1ToRed0,
) where

import DHCore.Dep.Context (tConSpineConApp, typeOfD)
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), logicalKindSubst (..))
import DHCore.Dep.Logical.Open.Elim (reflect0)
import DHCore.Dep.Logical.Open.Mono (skelWkRuntime)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Skeleton (
    NoTypeVarCtx (..),
    SkelTy (..),
    lenSig (..),
    logicalKindToValidU,
    skel0 (..),
    skelSubstCo,
    skelSubstIdxTy,
    skelSubstIndex,
    skelSubstRCo,
    skelUEnvIndep,
    skelUWith (..),
    skelUWithDropShift,
 )
import DHCore.Dep.Logical.Typing (Level (..), LogicalKind (..), LogicalRuntimeType (..))
import DHCore.Dep.Logical.Wk (Wk (..), WkOk (..), wkEAt (..), wkEntryAt (..), wkKindAt (..), wkTyAt (..))
import DHCore.Dep.Logical.WkCommute (
    wkEAtCoLam,
    wkEAtCoLamR,
    wkEAtLamR,
    wkEAtTLam,
    wkEntryAtCoer,
    wkEntryAtCoerR,
    wkEntryAtRet,
    wkEntryAtType,
    wkKindAtTy,
    wkKindAtType,
 )
import DHCore.Dep.Logical.WkInst (skelWkOk)
import DHCore.Dep.Logical.WkTyping (logicalKindWkOk, logicalRuntimeWkOk)
import DHCore.Dep.Meta (kindedCanon)
import DHCore.Dep.Retained (RetFunView (..), retFunView)
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (..), SubstAt (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Projection to Level 0 at a context]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'red1ToRed0' changes a 'Red1O' witness at a Level-0 runtime type into a
'Red0O' witness at the skeleton of the type. It copies the closed proof
of "DHCore.Dep.Logical.NbE" with three changes.

  * The 'R1Ne' case uses 'reflect0'.
  * A Kripke field of the result calls the Kripke field of the witness at
    the same world @w@ from @g@ to @g'@. The recursive call is at @g'@, so
    the proof takes @g'@ from the world ('worldTarget').
  * The closed proof gets the kind of the codomain at the context of the
    argument by substitution only. The open proof first weakens the kind
    of the codomain along @WkLift w@ ('WkOkLift'), then substitutes. The
    weakening goes under the binder of the codomain. The world itself is
    an extension: the proof does not need a lifted world. The skeleton
    of the codomain does not change: 'skelWkOk' at @WkLift w@ and the
    substitution lemmas of "DHCore.Dep.Logical.Skeleton" show it. They need
    'NoTypeVarCtx' of the extended target, which the world gives.

'tConAppAbsurd' and 'appLamRArg' are copies of the functions of
"DHCore.Dep.Logical.NbE" that it does not export. 'appLamRArg' is stated
at a general context. See Note [Slice 13b-3 design] in
"DHCore.Dep.Logical.KripkeProbe", part 6.
-}

-- | Refute a 'tConApp' equal to a type whose 'tConSpine' is 'NoConSpine'.
tConAppAbsurd ::
    foreach (d :: Nat) (ts :: List Ty) ->
    tConSpine (tConApp d ts) :~: NoConSpine ->
    a
tConAppAbsurd d ts eq = case tConSpineConApp d ts of
    Refl -> case eq of {}

-- | The argument derivation of an application of an 'ELamR', at the declared domain type.
appLamRArg ::
    foreach (sig :: Sig) (g :: List Entry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) ->
    HasType sig g (EApp (ELamR tm vis mp a body) u) res ->
    HasType sig g u a
appLamRArg sig g tm vis mp a body (TyApp (TyLamR _ _ _ dBody) dArg) =
    case typeOfD sig (ERet a : g) body dBody of
        Is r -> case retFunView tm vis mp a r of
            RequiredUnused _ -> dArg
appLamRArg sig g tm vis mp a body (TyAppR (TyLamR _ _ _ dBody) dArg) =
    case typeOfD sig (ERet a : g) body dBody of
        Is r -> case retFunView tm vis mp a r of
            KeptRetained -> dArg

{- | Project a Level-1 witness at a Level-0 runtime type to 'Red0O'
(structural on the type). See Note [Projection to Level 0 at a context].
-}
red1ToRed0 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (t :: Ty) (s :: SkelTy) (e :: Expr) ->
    NoTypeVarCtx g ->
    s :~: skel0 sig rt t ->
    LogicalRuntimeType sig g L0 t ->
    Red1O sig rt t g e ->
    Red0O sig rt s g e
red1ToRed0 _ _ _ _ _ _ _ _ Refl _ (R1Base _ r0) = r0
red1ToRed0 sig rt _ _ _ s _ _ _ _ (R1Ne nv) = reflect0 sig rt s nv
red1ToRed0 _ _ _ _ _ _ _ _ _ lrt (R1AllType _ _ _ _) = case lrt of
    LLiftedResult k -> case k of
        LKAllIdx _ wk _ -> case wk of {}
        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
red1ToRed0 sig rt rsig g (TAll _ _ (KTy a) b) _ _ ntv eq lrt (R1AllIdx (Is tm) (Is body) st fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKAllIdx _ _ kb -> case eq of
                Refl ->
                    RedBoxO
                        (Is (ETLam tm (KTy a) body))
                        (BVBare (Is tm) (Is a) (Is body) st)
                        ( \wd (Is u) dTApp -> case worldWk wd of
                            Is w -> case worldTarget g wd of
                                Is g1 -> case wkEntryAtType @Zero @(KTy a) w of
                                    Refl -> case wkKindAtTy @Zero @a w of
                                        Refl -> case wkKindAtType @(Succ Zero) w of
                                            Refl -> case wkEAtTLam @Zero @tm @(KTy a) @body w of
                                                Refl -> case dTApp of
                                                    TyTApp (TyTLam _ _ _) ku -> case kindedCanon u ku of
                                                        Refl ->
                                                            let kbW = logicalKindWkOk sig (WkLift w) (EType (KTy a) : g) b (WkOkLift (worldOk wd)) kb
                                                                vb = logicalKindToValidU sig rt rsig b (NTVTypeIdx ntv) kb
                                                                kbInst =
                                                                    logicalKindSubst
                                                                        sig
                                                                        Zero
                                                                        (EType (KTy (wkTyAt w Zero a)) : g1)
                                                                        g1
                                                                        (RANom (CoRefl unitBody))
                                                                        (unreflect u)
                                                                        (wkTyAt w (Succ Zero) b)
                                                                        (SZ (Is (EType (KTy (wkTyAt w Zero a)))) (HitType (Is u) ku))
                                                                        LTHIdx
                                                                        kbW
                                                                eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                                                    Refl -> case skelWkOk sig rt rsig (WkLift w) (EType (KTy a) : g) b (WkOkLift (worldOk wd)) (NTVTypeIdx (worldNoTypeVar wd)) kb of
                                                                        Refl -> case skelSubstIdxTy sig rt rsig u (wkTyAt w (Succ Zero) b) (NTVTypeIdx (worldNoTypeVar wd)) kbW of
                                                                            Refl -> Refl
                                                             in red1ToRed0
                                                                    sig
                                                                    rt
                                                                    rsig
                                                                    g1
                                                                    (instTy (wkTyAt w (Succ Zero) b) u)
                                                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                                                    (ETApp (wkEAt w Zero (ETLam tm (KTy a) body)) u)
                                                                    (worldNoTypeVar wd)
                                                                    eqSkel
                                                                    (LLiftedResult kbInst)
                                                                    (fn wd (Is u) ku dTApp)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
red1ToRed0 sig rt rsig g (TArr _ _ _ _ b) _ _ _ eq lrt (R1Arr (Is lam) bav _ fn) =
    case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy b) of
        Refl -> case eq of
            Refl ->
                let lrtB = case lrt of
                        LLiftedResult k -> case k of
                            LKArr _ _ _ kb -> LLiftedResult kb
                            LKArrPrim _ _ _ -> LPrimitiveResult
                            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                 in RedArrO
                        (Is lam)
                        (bareToArrVal bav)
                        ( \wd (Is u) dApp ru -> case worldWk wd of
                            Is w -> case worldTarget g wd of
                                Is g1 -> case skelWkRuntime sig rt rsig w g b wd lrtB of
                                    Refl ->
                                        red1ToRed0
                                            sig
                                            rt
                                            rsig
                                            g1
                                            (wkTyAt w Zero b)
                                            (skel0 sig rt b)
                                            (EApp (wkEAt w Zero lam) u)
                                            (worldNoTypeVar wd)
                                            Refl
                                            (logicalRuntimeWkOk sig w g b (worldOk wd) lrtB)
                                            (fn wd (Is u) dApp ru)
                        )
red1ToRed0 sig rt rsig g (TPi _ vis mp a b) _ _ ntv eq lrt (R1Pi (Is tm) (Is body) st _ fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKPi _ _ _ kb -> case eq of
                Refl ->
                    RedArrO
                        (Is (ELamR tm vis mp a body))
                        (AVBareLamR (Is tm) (Is vis) (Is mp) (Is a) (Is body) st)
                        ( \wd (Is u) dApp ru -> case worldWk wd of
                            Is w -> case worldTarget g wd of
                                Is g1 -> case wkEntryAtRet @Zero @a w of
                                    Refl -> case wkKindAtType @(Succ Zero) w of
                                        Refl -> case wkEAtLamR @Zero @tm @vis @mp @a @body w of
                                            Refl ->
                                                let kbW = logicalKindWkOk sig (WkLift w) (ERet a : g) b (WkOkLift (worldOk wd)) kb
                                                    du = appLamRArg sig g1 tm vis (wkTyAt w Zero mp) (wkTyAt w Zero a) (wkEAt w (Succ Zero) body) dApp
                                                    vb = logicalKindToValidU sig rt rsig b (NTVRet ntv) kb
                                                    kbInst =
                                                        logicalKindSubst
                                                            sig
                                                            Zero
                                                            (ERet (wkTyAt w Zero a) : g1)
                                                            g1
                                                            (RANom (CoRefl unitBody))
                                                            u
                                                            (wkTyAt w (Succ Zero) b)
                                                            (SZ (Is (ERet (wkTyAt w Zero a))) (HitRet (Is u) du))
                                                            LTHRet
                                                            kbW
                                                    eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                                        Refl -> case skelWkOk sig rt rsig (WkLift w) (ERet a : g) b (WkOkLift (worldOk wd)) (NTVRet (worldNoTypeVar wd)) kb of
                                                            Refl -> case skelSubstIndex sig rt rsig u (wkTyAt w (Succ Zero) b) (NTVRet (worldNoTypeVar wd)) kbW of
                                                                Refl -> Refl
                                                 in red1ToRed0
                                                        sig
                                                        rt
                                                        rsig
                                                        g1
                                                        (instTm (wkTyAt w (Succ Zero) b) u)
                                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                                        (EApp (wkEAt w Zero (ELamR tm vis mp a body)) u)
                                                        (worldNoTypeVar wd)
                                                        eqSkel
                                                        (LLiftedResult kbInst)
                                                        (fn wd (Is u) dApp ru)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
red1ToRed0 sig rt rsig g (TCoArr t1 t2 b) _ _ ntv eq lrt (R1CoArr (Is body) st fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKCoArr _ _ kb -> case eq of
                Refl ->
                    RedCoArrO
                        (Is (ECoLam t1 t2 body))
                        (CAVBare (Is t1) (Is t2) (Is body) st)
                        ( \wd (Is co) dCoApp -> case worldWk wd of
                            Is w -> case worldTarget g wd of
                                Is g1 -> case wkEntryAtCoer @Zero @t1 @t2 w of
                                    Refl -> case wkKindAtType @(Succ Zero) w of
                                        Refl -> case wkEAtCoLam @Zero @t1 @t2 @body w of
                                            Refl -> case dCoApp of
                                                TyCoApp (TyCoLam _ _ _ _) hco ->
                                                    let kbW = logicalKindWkOk sig (WkLift w) (ECoer t1 t2 : g) b (WkOkLift (worldOk wd)) kb
                                                        vb = logicalKindToValidU sig rt rsig b (NTVCoer ntv) kb
                                                        kbInst =
                                                            logicalKindSubst
                                                                sig
                                                                Zero
                                                                (ECoer (wkTyAt w Zero t1) (wkTyAt w Zero t2) : g1)
                                                                g1
                                                                (RANom co)
                                                                (ETy unitBody)
                                                                (wkTyAt w (Succ Zero) b)
                                                                (SZ (Is (ECoer (wkTyAt w Zero t1) (wkTyAt w Zero t2))) (HitCoer (Is co) hco))
                                                                LTHCoer
                                                                kbW
                                                        eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                                            Refl -> case skelWkOk sig rt rsig (WkLift w) (ECoer t1 t2 : g) b (WkOkLift (worldOk wd)) (NTVCoer (worldNoTypeVar wd)) kb of
                                                                Refl -> case skelSubstCo sig rt rsig co (wkTyAt w (Succ Zero) b) (NTVCoer (worldNoTypeVar wd)) kbW of
                                                                    Refl -> Refl
                                                     in red1ToRed0
                                                            sig
                                                            rt
                                                            rsig
                                                            g1
                                                            (instCo (wkTyAt w (Succ Zero) b) co)
                                                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                                            (ECoApp (wkEAt w Zero (ECoLam t1 t2 body)) co)
                                                            (worldNoTypeVar wd)
                                                            eqSkel
                                                            (LLiftedResult kbInst)
                                                            (fn wd (Is co) hco dCoApp)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
red1ToRed0 sig rt rsig g (TCoArrR t1 t2 b) _ _ ntv eq lrt (R1CoArrR (Is body) st fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKCoArrR _ _ kb -> case eq of
                Refl ->
                    RedCoArrRO
                        (Is (ECoLamR t1 t2 body))
                        (CARBare (Is t1) (Is t2) (Is body) st)
                        ( \wd (Is rco) dCoAppR -> case worldWk wd of
                            Is w -> case worldTarget g wd of
                                Is g1 -> case wkEntryAtCoerR @Zero @t1 @t2 w of
                                    Refl -> case wkKindAtType @(Succ Zero) w of
                                        Refl -> case wkEAtCoLamR @Zero @t1 @t2 @body w of
                                            Refl -> case dCoAppR of
                                                TyCoAppR (TyCoLamR _ _ _ _) hrco ->
                                                    let kbW = logicalKindWkOk sig (WkLift w) (ECoerR t1 t2 : g) b (WkOkLift (worldOk wd)) kb
                                                        vb = logicalKindToValidU sig rt rsig b (NTVCoerR ntv) kb
                                                        kbInst =
                                                            logicalKindSubst
                                                                sig
                                                                Zero
                                                                (ECoerR (wkTyAt w Zero t1) (wkTyAt w Zero t2) : g1)
                                                                g1
                                                                (RARep rco)
                                                                (ETy unitBody)
                                                                (wkTyAt w (Succ Zero) b)
                                                                (SZ (Is (ECoerR (wkTyAt w Zero t1) (wkTyAt w Zero t2))) (HitRep (Is rco) hrco))
                                                                LTHCoerR
                                                                kbW
                                                        eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                                            Refl -> case skelWkOk sig rt rsig (WkLift w) (ECoerR t1 t2 : g) b (WkOkLift (worldOk wd)) (NTVCoerR (worldNoTypeVar wd)) kb of
                                                                Refl -> case skelSubstRCo sig rt rsig rco (wkTyAt w (Succ Zero) b) (NTVCoerR (worldNoTypeVar wd)) kbW of
                                                                    Refl -> Refl
                                                     in red1ToRed0
                                                            sig
                                                            rt
                                                            rsig
                                                            g1
                                                            (instRCo (wkTyAt w (Succ Zero) b) rco)
                                                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                                            (ECoAppR (wkEAt w Zero (ECoLamR t1 t2 body)) rco)
                                                            (worldNoTypeVar wd)
                                                            eqSkel
                                                            (LLiftedResult kbInst)
                                                            (fn wd (Is rco) hrco dCoAppR)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
