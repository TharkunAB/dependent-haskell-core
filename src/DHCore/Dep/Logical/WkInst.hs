{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Weakening against instantiation and against the derived type forms of
the typing rules (Slice 13b-3, list B), and the invariance of 'skel0' under
weakening.

See Note [Weakening against instantiation].
-}
module DHCore.Dep.Logical.WkInst (
    -- * Shift equations of the typing rules
    shiftTyInstTm,
    shiftTyInstCo,
    shiftTyInstRCo,
    shiftTyLower,

    -- * Weakening against instantiation
    wkInstTm,
    wkInstTy,
    wkInstCo,
    wkInstRCo,
    wkLowerTy,
    wkRetFun,
    wkTConApp,
    wkReflect,
    wkFreshTyZero,

    -- * Weakening against the match and construction forms
    wkSlotPisAt (..),
    wkFieldPisAt (..),
    wkGAltTy,
    wkAltTy,
    wkSubstParamsD,
    wkTyArgs,
    wkRevTys,
    wkArgsConsTy,
    wkArgsConsCo,

    -- * Skeletons
    noTypeVarUnInsert,
    skelWk,
    skelWkOk,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Insert (..))
import DHCore.Dep.Fresh (FreshTy, freshShiftTy)
import DHCore.Dep.Lemmas (shiftInstTy)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), skel0 (..), skelShift)
import DHCore.Dep.Logical.Typing (Level (..), LogicalKind)
import DHCore.Dep.Logical.Wk (
    Wk (..),
    WkChain (..),
    WkOk,
    wkArgsAt (..),
    wkCoAt (..),
    wkEAt (..),
    wkOkChain (..),
    wkRCoAt (..),
    wkTyAt (..),
    wkTysAt (..),
 )
import DHCore.Dep.Logical.WkTyping (logicalKindWkChain)
import DHCore.Dep.Params (shiftParamsDTy, shiftTyArgs)
import DHCore.Dep.Reflect (shiftCohRepl, shiftReflect)
import DHCore.Dep.Retained (mkRetFun (..), shiftRetFun)
import DHCore.Dep.Sig (RoleTable, Sig, Slot, galtTy (..), shiftFieldPis (..), shiftSlotPis (..))
import DHCore.Dep.StepLemmas (shiftApplyTyArgs, shiftRevTys, shiftWitnessInst)
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RCo,
    RetVis,
    TermMode (..),
    Ty (..),
    altTy (..),
    coerRepl (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    reflect (..),
    repRepl (..),
    revTys (..),
    shiftCo (..),
    shiftE (..),
    shiftRCo (..),
    shiftTy (..),
    substParamsD (..),
    tConApp (..),
    termRepl (..),
    tyArgs (..),
    unitBody (..),
 )
import DHCore.Dep.Typing (Entry (..), RolesSig)
import DHCore.Dep.Weaken (shiftAltTy, shiftGAltTy)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Weakening against instantiation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The typing rules of 'LogicalHasType' give their conclusions with derived
type forms: 'instTm', 'instTy', 'instCo', 'instRCo', 'lowerTy', 'mkRetFun',
'tConApp', 'galtTy' and 'altTy'. The Kripke relation of Slice 13b-3 reads
these forms in a weakened context. Each lemma here moves a weakening into
the form, as logrel-mltt @wk-β@ does (Abel, Öhman and Vezzosi, POPL 2018,
Definition/Untyped/Properties.agda).

Each lemma is an induction on the weakening over one shift equation:

  * 'WkId': both sides are equal.
  * 'WkStep' @w@: the induction hypothesis, then the shift equation at the
    cutoff @c@.
  * 'WkLift' @w@: the induction hypothesis at @Succ c@.

The shift equations for 'instTy' ('shiftWitnessInst'), 'mkRetFun'
('shiftRetFun'), 'tConApp' ('shiftApplyTyArgs'), 'reflect',
'galtTy', 'altTy', 'substParamsD', 'tyArgs' and 'revTys' exist. The
equations for 'instTm', 'instCo', 'instRCo' and 'lowerTy' are inline in
'DHCore.Dep.Weaken.tyWk' and 'DHCore.Dep.Logical.Weaken.logicalHasTypeWk'
as calls of 'shiftInstTy' at cutoff 'Zero'. This module names them
('shiftTyInstTm', 'shiftTyInstCo', 'shiftTyInstRCo', 'shiftTyLower').

'wkSlotPisAt' and 'wkFieldPisAt' are the actions of a weakening on the
field multiplicities of a match alternative. They iterate 'shiftSlotPis'
and 'shiftFieldPis', as the actions in "DHCore.Dep.Logical.Wk" iterate the
shifts. See Note [Weakenings as one type] in "DHCore.Dep.Logical.Wk".

'skelWk' needs 'NoTypeVarCtx', because 'skelShift' needs it. A Kripke
clause has the target context @g'@. 'noTypeVarUnInsert' moves
'NoTypeVarCtx' from the target of an 'Insert' to its source, so 'skelWk'
takes 'NoTypeVarCtx' of the target only.
-}

-- ---------------------------------------------------------------------------
-- Shift equations of the typing rules
-- ---------------------------------------------------------------------------

-- | 'shiftTy' moves into 'instTm'.
shiftTyInstTm :: foreach (c :: Nat) (b :: Ty) (e :: Expr) -> shiftTy c (instTm b e) :~: instTm (shiftTy (Succ c) b) (shiftE c e)
shiftTyInstTm c b e = case shiftInstTy Zero c LEZero (termRepl e) b of
    Refl -> case shiftCohRepl c (CoRefl unitBody) e of Refl -> Refl

-- | 'shiftTy' moves into 'instCo'.
shiftTyInstCo :: foreach (c :: Nat) (b :: Ty) (co :: Co) -> shiftTy c (instCo b co) :~: instCo (shiftTy (Succ c) b) (shiftCo c co)
shiftTyInstCo c b co = case shiftInstTy Zero c LEZero (coerRepl co) b of Refl -> Refl

-- | 'shiftTy' moves into 'instRCo'.
shiftTyInstRCo :: foreach (c :: Nat) (b :: Ty) (rco :: RCo) -> shiftTy c (instRCo b rco) :~: instRCo (shiftTy (Succ c) b) (shiftRCo c rco)
shiftTyInstRCo c b rco = case shiftInstTy Zero c LEZero (repRepl rco) b of Refl -> Refl

-- | 'shiftTy' moves into 'lowerTy'.
shiftTyLower :: foreach (c :: Nat) (b :: Ty) -> shiftTy c (lowerTy b) :~: lowerTy (shiftTy (Succ c) b)
shiftTyLower c b =
    case shiftInstTy Zero c LEZero (coerRepl (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) b of
        Refl -> Refl

-- ---------------------------------------------------------------------------
-- Weakening against instantiation
-- ---------------------------------------------------------------------------

-- | 'wkTyAt' moves into 'instTm'. See Note [Weakening against instantiation].
wkInstTm ::
    foreach (w :: Wk) (c :: Nat) (b :: Ty) (e :: Expr) ->
    wkTyAt w c (instTm b e) :~: instTm (wkTyAt w (Succ c) b) (wkEAt w c e)
wkInstTm WkId _ _ _ = Refl
wkInstTm (WkStep w) c b e = case wkInstTm w c b e of
    Refl -> shiftTyInstTm c (wkTyAt w (Succ c) b) (wkEAt w c e)
wkInstTm (WkLift w) c b e = wkInstTm w (Succ c) b e

-- | 'wkTyAt' moves into 'instTy'.
wkInstTy ::
    foreach (w :: Wk) (c :: Nat) (b :: Ty) (t :: Ty) ->
    wkTyAt w c (instTy b t) :~: instTy (wkTyAt w (Succ c) b) (wkTyAt w c t)
wkInstTy WkId _ _ _ = Refl
wkInstTy (WkStep w) c b t = case wkInstTy w c b t of
    Refl -> shiftWitnessInst c (wkTyAt w c t) (wkTyAt w (Succ c) b)
wkInstTy (WkLift w) c b t = wkInstTy w (Succ c) b t

-- | 'wkTyAt' moves into 'instCo'.
wkInstCo ::
    foreach (w :: Wk) (c :: Nat) (b :: Ty) (co :: Co) ->
    wkTyAt w c (instCo b co) :~: instCo (wkTyAt w (Succ c) b) (wkCoAt w c co)
wkInstCo WkId _ _ _ = Refl
wkInstCo (WkStep w) c b co = case wkInstCo w c b co of
    Refl -> shiftTyInstCo c (wkTyAt w (Succ c) b) (wkCoAt w c co)
wkInstCo (WkLift w) c b co = wkInstCo w (Succ c) b co

-- | 'wkTyAt' moves into 'instRCo'.
wkInstRCo ::
    foreach (w :: Wk) (c :: Nat) (b :: Ty) (rco :: RCo) ->
    wkTyAt w c (instRCo b rco) :~: instRCo (wkTyAt w (Succ c) b) (wkRCoAt w c rco)
wkInstRCo WkId _ _ _ = Refl
wkInstRCo (WkStep w) c b rco = case wkInstRCo w c b rco of
    Refl -> shiftTyInstRCo c (wkTyAt w (Succ c) b) (wkRCoAt w c rco)
wkInstRCo (WkLift w) c b rco = wkInstRCo w (Succ c) b rco

-- | 'wkTyAt' moves into 'lowerTy'.
wkLowerTy ::
    foreach (w :: Wk) (c :: Nat) (b :: Ty) ->
    wkTyAt w c (lowerTy b) :~: lowerTy (wkTyAt w (Succ c) b)
wkLowerTy WkId _ _ = Refl
wkLowerTy (WkStep w) c b = case wkLowerTy w c b of
    Refl -> shiftTyLower c (wkTyAt w (Succ c) b)
wkLowerTy (WkLift w) c b = wkLowerTy w (Succ c) b

-- | 'wkTyAt' moves into 'mkRetFun'.
wkRetFun ::
    foreach (w :: Wk) (c :: Nat) (tm :: TermMode) (v :: RetVis) (pi :: Ty) (a :: Ty) (b :: Ty) ->
    wkTyAt w c (mkRetFun tm v pi a b) :~: mkRetFun tm v (wkTyAt w c pi) (wkTyAt w c a) (wkTyAt w (Succ c) b)
wkRetFun WkId _ _ _ _ _ _ = Refl
wkRetFun (WkStep w) c tm v pi a b = case wkRetFun w c tm v pi a b of
    Refl -> shiftRetFun c tm v (wkTyAt w c pi) (wkTyAt w c a) (wkTyAt w (Succ c) b)
wkRetFun (WkLift w) c tm v pi a b = wkRetFun w (Succ c) tm v pi a b

-- | 'wkTyAt' moves into 'tConApp'.
wkTConApp ::
    foreach (w :: Wk) (c :: Nat) (d :: Nat) (ts :: List Ty) ->
    wkTyAt w c (tConApp d ts) :~: tConApp d (wkTysAt w c ts)
wkTConApp WkId _ _ _ = Refl
wkTConApp (WkStep w) c d ts = case wkTConApp w c d ts of
    Refl -> shiftApplyTyArgs c (TCon d) (wkTysAt w c ts)
wkTConApp (WkLift w) c d ts = wkTConApp w (Succ c) d ts

-- | 'wkTyAt' moves into 'reflect'.
wkReflect ::
    foreach (w :: Wk) (c :: Nat) (e :: Expr) ->
    wkTyAt w c (reflect e) :~: reflect (wkEAt w c e)
wkReflect WkId _ _ = Refl
wkReflect (WkStep w) c e = case wkReflect w c e of
    Refl -> shiftReflect c (wkEAt w c e)
wkReflect (WkLift w) c e = wkReflect w (Succ c) e

{- | A weakening above the binder keeps the binder unused. This is the
freshness premise of the unused required binder ('requiredFun').
-}
wkFreshTyZero ::
    forall (b :: Ty).
    foreach (w :: Wk) (c :: Nat) ->
    FreshTy Zero b ->
    FreshTy Zero (wkTyAt w (Succ c) b)
wkFreshTyZero WkId _ fr = fr
wkFreshTyZero (WkStep w) c fr = freshShiftTy (Succ c) (wkFreshTyZero w c fr)
wkFreshTyZero (WkLift w) c fr = wkFreshTyZero w (Succ c) fr

-- ---------------------------------------------------------------------------
-- Weakening against the match and construction forms
-- ---------------------------------------------------------------------------

-- | The action of a weakening on the field multiplicities of an ordinary alternative.
wkSlotPisAt :: Wk -> Nat -> List Slot -> List Ty -> List Ty
wkSlotPisAt WkId _ _ pis = pis
wkSlotPisAt (WkStep w) c slots pis = shiftSlotPis c slots (wkSlotPisAt w c slots pis)
wkSlotPisAt (WkLift w) c slots pis = wkSlotPisAt w (Succ c) slots pis

-- | The action of a weakening on the field multiplicities of a retained alternative.
wkFieldPisAt :: Wk -> Nat -> List Ty -> List Ty
wkFieldPisAt WkId _ pis = pis
wkFieldPisAt (WkStep w) c pis = shiftFieldPis c (wkFieldPisAt w c pis)
wkFieldPisAt (WkLift w) c pis = wkFieldPisAt w (Succ c) pis

-- | 'wkTyAt' moves into 'galtTy'.
wkGAltTy ::
    foreach (w :: Wk) (c :: Nat) (slots :: List Slot) (pis :: List Ty) (env :: List Ty) (r :: Ty) ->
    wkTyAt w c (galtTy slots pis (tyArgs env) r)
        :~: galtTy slots (wkSlotPisAt w c slots pis) (tyArgs (wkTysAt w c env)) (wkTyAt w c r)
wkGAltTy WkId _ _ _ _ _ = Refl
wkGAltTy (WkStep w) c slots pis env r = case wkGAltTy w c slots pis env r of
    Refl -> shiftGAltTy c slots (wkSlotPisAt w c slots pis) (wkTysAt w c env) (wkTyAt w c r)
wkGAltTy (WkLift w) c slots pis env r = wkGAltTy w (Succ c) slots pis env r

-- | 'wkTyAt' moves into 'altTy'.
wkAltTy ::
    forall d j.
    foreach (w :: Wk) (c :: Nat) (pis :: List Ty) (fs :: List Ty) (env :: List Arg) (i :: Ty) (ts :: List Ty) (r :: Ty) (acc :: List Ty) ->
    wkTyAt w c (altTy pis fs env i d j ts r acc)
        :~: altTy (wkFieldPisAt w c pis) fs (wkArgsAt w c env) (wkTyAt w c i) d j (wkTysAt w c ts) (wkTyAt w c r) (wkTysAt w c acc)
wkAltTy WkId _ _ _ _ _ _ _ _ = Refl
wkAltTy (WkStep w) c pis fs env i ts r acc = case wkAltTy @d @j w c pis fs env i ts r acc of
    Refl -> shiftAltTy @d @j c (wkFieldPisAt w c pis) fs (wkArgsAt w c env) (wkTyAt w c i) (wkTysAt w c ts) (wkTyAt w c r) (wkTysAt w c acc)
wkAltTy (WkLift w) c pis fs env i ts r acc = wkAltTy @d @j w (Succ c) pis fs env i ts r acc

-- | 'wkTyAt' moves into 'substParamsD' at depth 'Zero'.
wkSubstParamsD ::
    foreach (w :: Wk) (c :: Nat) (env :: List Arg) (f :: Ty) ->
    wkTyAt w c (substParamsD Zero env f) :~: substParamsD Zero (wkArgsAt w c env) f
wkSubstParamsD WkId _ _ _ = Refl
wkSubstParamsD (WkStep w) c env f = case wkSubstParamsD w c env f of
    Refl -> shiftParamsDTy Zero c (wkArgsAt w c env) f
wkSubstParamsD (WkLift w) c env f = wkSubstParamsD w (Succ c) env f

-- | 'wkArgsAt' moves into 'tyArgs'.
wkTyArgs ::
    foreach (w :: Wk) (c :: Nat) (ts :: List Ty) ->
    wkArgsAt w c (tyArgs ts) :~: tyArgs (wkTysAt w c ts)
wkTyArgs WkId _ _ = Refl
wkTyArgs (WkStep w) c ts = case wkTyArgs w c ts of
    Refl -> shiftTyArgs c (wkTysAt w c ts)
wkTyArgs (WkLift w) c ts = wkTyArgs w (Succ c) ts

-- | 'wkTysAt' moves into 'revTys'.
wkRevTys ::
    foreach (w :: Wk) (c :: Nat) (ts :: List Ty) ->
    wkTysAt w c (revTys ts) :~: revTys (wkTysAt w c ts)
wkRevTys WkId _ _ = Refl
wkRevTys (WkStep w) c ts = case wkRevTys w c ts of
    Refl -> shiftRevTys c (wkTysAt w c ts)
wkRevTys (WkLift w) c ts = wkRevTys w (Succ c) ts

-- | 'wkArgsAt' moves into a type argument at the head of an environment.
wkArgsConsTy ::
    foreach (w :: Wk) (c :: Nat) (t :: Ty) (env :: List Arg) ->
    wkArgsAt w c (ArgTy t : env) :~: ArgTy (wkTyAt w c t) : wkArgsAt w c env
wkArgsConsTy WkId _ _ _ = Refl
wkArgsConsTy (WkStep w) c t env = case wkArgsConsTy w c t env of Refl -> Refl
wkArgsConsTy (WkLift w) c t env = wkArgsConsTy w (Succ c) t env

-- | 'wkArgsAt' moves into a coercion argument at the head of an environment.
wkArgsConsCo ::
    foreach (w :: Wk) (c :: Nat) (co :: Co) (env :: List Arg) ->
    wkArgsAt w c (ArgCo co : env) :~: ArgCo (wkCoAt w c co) : wkArgsAt w c env
wkArgsConsCo WkId _ _ _ = Refl
wkArgsConsCo (WkStep w) c co env = case wkArgsConsCo w c co env of Refl -> Refl
wkArgsConsCo (WkLift w) c co env = wkArgsConsCo w (Succ c) co env

-- ---------------------------------------------------------------------------
-- Skeletons
-- ---------------------------------------------------------------------------

{- | Remove an inserted entry from a context without type variables. See
Note [Weakening against instantiation].
-}
noTypeVarUnInsert ::
    forall {c} {en} {g'}.
    foreach (g1 :: List Entry) ->
    Insert c en g1 g' ->
    NoTypeVarCtx g' ->
    NoTypeVarCtx g1
noTypeVarUnInsert _ InsZ ntv = case ntv of
    NTVTypeIdx n -> n
    NTVTerm n -> n
    NTVRet n -> n
    NTVTypeR n -> n
    NTVCoer n -> n
    NTVCoerR n -> n
noTypeVarUnInsert (EType (KTy _) : g1) (InsS ins) (NTVTypeIdx n) = NTVTypeIdx (noTypeVarUnInsert g1 ins n)
noTypeVarUnInsert (EType KType : _) (InsS _) ntv = case ntv of {}
noTypeVarUnInsert (EType (KUnboxed _) : _) (InsS _) ntv = case ntv of {}
noTypeVarUnInsert (EType (KFun _ _ _) : _) (InsS _) ntv = case ntv of {}
noTypeVarUnInsert (EType (KCoFun _ _ _) : _) (InsS _) ntv = case ntv of {}
noTypeVarUnInsert (ETerm _ : g1) (InsS ins) (NTVTerm n) = NTVTerm (noTypeVarUnInsert g1 ins n)
noTypeVarUnInsert (ERet _ : g1) (InsS ins) (NTVRet n) = NTVRet (noTypeVarUnInsert g1 ins n)
noTypeVarUnInsert (ETypeR _ : g1) (InsS ins) (NTVTypeR n) = NTVTypeR (noTypeVarUnInsert g1 ins n)
noTypeVarUnInsert (ECoer _ _ : g1) (InsS ins) (NTVCoer n) = NTVCoer (noTypeVarUnInsert g1 ins n)
noTypeVarUnInsert (ECoerR _ _ : g1) (InsS ins) (NTVCoerR n) = NTVCoerR (noTypeVarUnInsert g1 ins n)
noTypeVarUnInsert (ESizeOrd _ : _) (InsS _) ntv = case ntv of {}
noTypeVarUnInsert (ESizeSub _ _ : _) (InsS _) ntv = case ntv of {}

{- | A weakening does not change the skeleton of an 'L0' type, in contexts
without type variables. See Note [Weakening against instantiation].
-}
skelWk ::
    forall {g'} {g} {k}.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (c :: Nat) (w :: Wk) (t :: Ty) ->
    WkChain c w g' g ->
    NoTypeVarCtx g' ->
    LogicalKind sig g L0 t k ->
    skel0 sig rt (wkTyAt w c t) :~: skel0 sig rt t
skelWk _ _ _ _ WkId _ WkChainId _ _ = Refl
skelWk sig rt rsig c (WkStep w) t (WkChainStep g1 wo ins) ntv kt =
    case noTypeVarUnInsert g1 ins ntv of
        ntv1 -> case skelShift sig rt rsig c (wkTyAt w c t) ntv1 (logicalKindWkChain sig c w t wo kt) of
            Refl -> skelWk sig rt rsig c w t wo ntv1 kt
skelWk sig rt rsig c (WkLift w) t (WkChainLift wo) ntv kt = skelWk sig rt rsig (Succ c) w t wo ntv kt

-- | 'skelWk' along a 'WkOk'.
skelWkOk ::
    forall {g'} {k}.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (w :: Wk) (g :: List Entry) (t :: Ty) ->
    WkOk w g' g ->
    NoTypeVarCtx g' ->
    LogicalKind sig g L0 t k ->
    skel0 sig rt (wkTyAt w Zero t) :~: skel0 sig rt t
skelWkOk sig rt rsig w g t wo = skelWk sig rt rsig Zero w t (wkOkChain w g wo)
