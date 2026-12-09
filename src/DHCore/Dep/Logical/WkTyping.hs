{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Typed weakening of the logical judgments along a 'WkChain' and along a
'WkOk' (Slice 13b-1). Each lemma is a fold of a single-insert lemma.

See Note [Weakenings as one type] in "DHCore.Dep.Logical.Wk", decision 3.
-}
module DHCore.Dep.Logical.WkTyping (
    lookupWkChain,
    lookupWkOk,
    wfKindWkChain,
    wfKindWkOk,
    kindWkChain,
    kindWkOk,
    coWkChain,
    coWkOk,
    rcoWkChain,
    rcoWkOk,
    logicalWfIdxWkChain,
    logicalWfIdxWkOk,
    logicalKindWkChain,
    logicalKindWkOk,
    logicalKArgsWkChain,
    logicalKArgsWkOk,
    logicalRuntimeWkChain,
    logicalRuntimeWkOk,
    logicalHasTypeWkChain,
    logicalHasTypeWkOk,
    hasTypeWkChain,
    hasTypeWkOk,
    logicalLitBranchesWkChain,
    logicalLitBranchesWkOk,
    logicalSlotsOkWkChain,
    logicalSlotsOkWkOk,
    logicalAltsOkWkChain,
    logicalAltsOkWkOk,
    logicalAltsROkWkChain,
    logicalAltsROkWkOk,
) where

import DHCore.Dep.Context (lookupWk)
import DHCore.Dep.Logical.NbE (logicalKArgsWk, logicalKindWk, logicalRuntimeWk, logicalWfIdxWk)
import DHCore.Dep.Logical.Typing (
    LogicalAltsOk,
    LogicalAltsROk,
    LogicalHasType,
    LogicalKArgs,
    LogicalKind,
    LogicalLitBranches,
    LogicalRuntimeType,
    LogicalSlotsOk,
    LogicalWfIdxKind,
 )
import DHCore.Dep.Logical.Weaken (logicalAltsOkWk, logicalAltsROkWk, logicalHasTypeWk, logicalLitBranchesWk, logicalSlotsOkWk)
import DHCore.Dep.Logical.Wk (
    Wk (..),
    WkChain (..),
    WkOk,
    wkCoAt (..),
    wkEAt (..),
    wkEntryAt (..),
    wkEsAt (..),
    wkKindAt (..),
    wkOkChain (..),
    wkRArgsAt (..),
    wkRCoAt (..),
    wkTyAt (..),
    wkTysAt (..),
    wkVarAt (..),
 )
import DHCore.Dep.Sig (Con, Sig, Slot)
import DHCore.Dep.Syntax (Co, Expr, Kind, RArg, RCo, Ty, tyArgs (..))
import DHCore.Dep.Typing (CoHas, Entry, HasKind, HasType, LookupEntry, RCoHas, WfKind)
import DHCore.Dep.Weaken (coWk, kindWk, rcoWk, tyWk, wfKindWk)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | 'lookupWk' along a 'WkChain'. It needs no retained argument.
lookupWkChain ::
    forall {c} {w} {g'} {g} {x} {en}.
    WkChain c w g' g ->
    LookupEntry g x en ->
    LookupEntry g' (wkVarAt w c x) (wkEntryAt w c en)
lookupWkChain WkChainId l = l
lookupWkChain (WkChainStep g1 wo ins) l = lookupWk g1 ins (lookupWkChain wo l)
lookupWkChain (WkChainLift wo) l = lookupWkChain wo l

-- | 'lookupWk' along a 'WkOk'.
lookupWkOk ::
    forall {g'} {x} {en}.
    foreach (w :: Wk) (g :: List Entry) ->
    WkOk w g' g ->
    LookupEntry g x en ->
    LookupEntry g' (wkVarAt w Zero x) (wkEntryAt w Zero en)
lookupWkOk w g wo = lookupWkChain (wkOkChain w g wo)

-- | 'wfKindWk' along a 'WkChain'.
wfKindWkChain ::
    forall {g'} {g}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (k :: Kind) ->
    WkChain c w g' g ->
    WfKind sig g k ->
    WfKind sig g' (wkKindAt w c k)
wfKindWkChain _ _ WkId _ WkChainId d = d
wfKindWkChain sig c (WkStep w) k (WkChainStep g1 wo ins) d =
    wfKindWk sig c g1 (wkKindAt w c k) ins (wfKindWkChain sig c w k wo d)
wfKindWkChain sig c (WkLift w) k (WkChainLift wo) d = wfKindWkChain sig (Succ c) w k wo d

-- | 'wfKindWk' along a 'WkOk'.
wfKindWkOk ::
    forall {g'}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (k :: Kind) ->
    WkOk w g' g ->
    WfKind sig g k ->
    WfKind sig g' (wkKindAt w Zero k)
wfKindWkOk sig w g k wo = wfKindWkChain sig Zero w k (wkOkChain w g wo)

-- | 'kindWk' along a 'WkChain'.
kindWkChain ::
    forall {g'} {g} {k}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (t :: Ty) ->
    WkChain c w g' g ->
    HasKind sig g t k ->
    HasKind sig g' (wkTyAt w c t) (wkKindAt w c k)
kindWkChain _ _ WkId _ WkChainId d = d
kindWkChain sig c (WkStep w) t (WkChainStep g1 wo ins) d =
    kindWk sig c g1 (wkTyAt w c t) ins (kindWkChain sig c w t wo d)
kindWkChain sig c (WkLift w) t (WkChainLift wo) d = kindWkChain sig (Succ c) w t wo d

-- | 'kindWk' along a 'WkOk'.
kindWkOk ::
    forall {g'} {k}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (t :: Ty) ->
    WkOk w g' g ->
    HasKind sig g t k ->
    HasKind sig g' (wkTyAt w Zero t) (wkKindAt w Zero k)
kindWkOk sig w g t wo = kindWkChain sig Zero w t (wkOkChain w g wo)

-- | 'coWk' along a 'WkChain'.
coWkChain ::
    forall {g'} {g} {t1} {t2}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (co :: Co) ->
    WkChain c w g' g ->
    CoHas sig g co t1 t2 ->
    CoHas sig g' (wkCoAt w c co) (wkTyAt w c t1) (wkTyAt w c t2)
coWkChain _ _ WkId _ WkChainId d = d
coWkChain sig c (WkStep w) co (WkChainStep g1 wo ins) d =
    coWk sig c g1 (wkCoAt w c co) ins (coWkChain sig c w co wo d)
coWkChain sig c (WkLift w) co (WkChainLift wo) d = coWkChain sig (Succ c) w co wo d

-- | 'coWk' along a 'WkOk'.
coWkOk ::
    forall {g'} {t1} {t2}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (co :: Co) ->
    WkOk w g' g ->
    CoHas sig g co t1 t2 ->
    CoHas sig g' (wkCoAt w Zero co) (wkTyAt w Zero t1) (wkTyAt w Zero t2)
coWkOk sig w g co wo = coWkChain sig Zero w co (wkOkChain w g wo)

-- | 'rcoWk' along a 'WkChain'.
rcoWkChain ::
    forall {g'} {g} {t1} {t2}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (rco :: RCo) ->
    WkChain c w g' g ->
    RCoHas sig g rco t1 t2 ->
    RCoHas sig g' (wkRCoAt w c rco) (wkTyAt w c t1) (wkTyAt w c t2)
rcoWkChain _ _ WkId _ WkChainId d = d
rcoWkChain sig c (WkStep w) rco (WkChainStep g1 wo ins) d =
    rcoWk sig c g1 (wkRCoAt w c rco) ins (rcoWkChain sig c w rco wo d)
rcoWkChain sig c (WkLift w) rco (WkChainLift wo) d = rcoWkChain sig (Succ c) w rco wo d

-- | 'rcoWk' along a 'WkOk'.
rcoWkOk ::
    forall {g'} {t1} {t2}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (rco :: RCo) ->
    WkOk w g' g ->
    RCoHas sig g rco t1 t2 ->
    RCoHas sig g' (wkRCoAt w Zero rco) (wkTyAt w Zero t1) (wkTyAt w Zero t2)
rcoWkOk sig w g rco wo = rcoWkChain sig Zero w rco (wkOkChain w g wo)

-- | 'logicalWfIdxWk' along a 'WkChain'.
logicalWfIdxWkChain ::
    forall {g'} {g}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (k :: Kind) ->
    WkChain c w g' g ->
    LogicalWfIdxKind sig g k ->
    LogicalWfIdxKind sig g' (wkKindAt w c k)
logicalWfIdxWkChain _ _ WkId _ WkChainId d = d
logicalWfIdxWkChain sig c (WkStep w) k (WkChainStep g1 wo ins) d =
    logicalWfIdxWk sig c g1 (wkKindAt w c k) ins (logicalWfIdxWkChain sig c w k wo d)
logicalWfIdxWkChain sig c (WkLift w) k (WkChainLift wo) d = logicalWfIdxWkChain sig (Succ c) w k wo d

-- | 'logicalWfIdxWk' along a 'WkOk'.
logicalWfIdxWkOk ::
    forall {g'}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (k :: Kind) ->
    WkOk w g' g ->
    LogicalWfIdxKind sig g k ->
    LogicalWfIdxKind sig g' (wkKindAt w Zero k)
logicalWfIdxWkOk sig w g k wo = logicalWfIdxWkChain sig Zero w k (wkOkChain w g wo)

-- | 'logicalKindWk' along a 'WkChain'.
logicalKindWkChain ::
    forall {g'} {g} {lvl} {k}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (t :: Ty) ->
    WkChain c w g' g ->
    LogicalKind sig g lvl t k ->
    LogicalKind sig g' lvl (wkTyAt w c t) (wkKindAt w c k)
logicalKindWkChain _ _ WkId _ WkChainId d = d
logicalKindWkChain sig c (WkStep w) t (WkChainStep g1 wo ins) d =
    logicalKindWk sig c g1 (wkTyAt w c t) ins (logicalKindWkChain sig c w t wo d)
logicalKindWkChain sig c (WkLift w) t (WkChainLift wo) d = logicalKindWkChain sig (Succ c) w t wo d

-- | 'logicalKindWk' along a 'WkOk'.
logicalKindWkOk ::
    forall {g'} {lvl} {k}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (t :: Ty) ->
    WkOk w g' g ->
    LogicalKind sig g lvl t k ->
    LogicalKind sig g' lvl (wkTyAt w Zero t) (wkKindAt w Zero k)
logicalKindWkOk sig w g t wo = logicalKindWkChain sig Zero w t (wkOkChain w g wo)

-- | 'logicalKArgsWk' along a 'WkChain'.
logicalKArgsWkChain ::
    forall {g'} {g}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    WkChain c w g' g ->
    LogicalKArgs sig g ts ks env ->
    LogicalKArgs sig g' (wkTysAt w c ts) ks (wkTysAt w c env)
logicalKArgsWkChain _ _ WkId _ _ _ WkChainId d = d
logicalKArgsWkChain sig c (WkStep w) ts ks env (WkChainStep g1 wo ins) d =
    logicalKArgsWk sig c g1 (wkTysAt w c ts) ks (wkTysAt w c env) ins (logicalKArgsWkChain sig c w ts ks env wo d)
logicalKArgsWkChain sig c (WkLift w) ts ks env (WkChainLift wo) d = logicalKArgsWkChain sig (Succ c) w ts ks env wo d

-- | 'logicalKArgsWk' along a 'WkOk'.
logicalKArgsWkOk ::
    forall {g'}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    WkOk w g' g ->
    LogicalKArgs sig g ts ks env ->
    LogicalKArgs sig g' (wkTysAt w Zero ts) ks (wkTysAt w Zero env)
logicalKArgsWkOk sig w g ts ks env wo = logicalKArgsWkChain sig Zero w ts ks env (wkOkChain w g wo)

-- | 'logicalRuntimeWk' along a 'WkChain'.
logicalRuntimeWkChain ::
    forall {g'} {g} {lvl}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (t :: Ty) ->
    WkChain c w g' g ->
    LogicalRuntimeType sig g lvl t ->
    LogicalRuntimeType sig g' lvl (wkTyAt w c t)
logicalRuntimeWkChain _ _ WkId _ WkChainId d = d
logicalRuntimeWkChain sig c (WkStep w) t (WkChainStep g1 wo ins) d =
    logicalRuntimeWk sig c g1 (wkTyAt w c t) ins (logicalRuntimeWkChain sig c w t wo d)
logicalRuntimeWkChain sig c (WkLift w) t (WkChainLift wo) d = logicalRuntimeWkChain sig (Succ c) w t wo d

-- | 'logicalRuntimeWk' along a 'WkOk'.
logicalRuntimeWkOk ::
    forall {g'} {lvl}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (t :: Ty) ->
    WkOk w g' g ->
    LogicalRuntimeType sig g lvl t ->
    LogicalRuntimeType sig g' lvl (wkTyAt w Zero t)
logicalRuntimeWkOk sig w g t wo = logicalRuntimeWkChain sig Zero w t (wkOkChain w g wo)

-- | 'logicalHasTypeWk' along a 'WkChain'.
logicalHasTypeWkChain ::
    forall {g'} {g} {lvl} {a}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (e :: Expr) ->
    WkChain c w g' g ->
    LogicalHasType sig g lvl e a ->
    LogicalHasType sig g' lvl (wkEAt w c e) (wkTyAt w c a)
logicalHasTypeWkChain _ _ WkId _ WkChainId d = d
logicalHasTypeWkChain sig c (WkStep w) e (WkChainStep g1 wo ins) d =
    logicalHasTypeWk sig c g1 (wkEAt w c e) ins (logicalHasTypeWkChain sig c w e wo d)
logicalHasTypeWkChain sig c (WkLift w) e (WkChainLift wo) d = logicalHasTypeWkChain sig (Succ c) w e wo d

-- | 'logicalHasTypeWk' along a 'WkOk'.
logicalHasTypeWkOk ::
    forall {g'} {lvl} {a}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    WkOk w g' g ->
    LogicalHasType sig g lvl e a ->
    LogicalHasType sig g' lvl (wkEAt w Zero e) (wkTyAt w Zero a)
logicalHasTypeWkOk sig w g e wo = logicalHasTypeWkChain sig Zero w e (wkOkChain w g wo)

-- | 'tyWk' along a 'WkChain'.
hasTypeWkChain ::
    forall {g'} {g} {a}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (e :: Expr) ->
    WkChain c w g' g ->
    HasType sig g e a ->
    HasType sig g' (wkEAt w c e) (wkTyAt w c a)
hasTypeWkChain _ _ WkId _ WkChainId d = d
hasTypeWkChain sig c (WkStep w) e (WkChainStep g1 wo ins) d =
    tyWk sig c g1 (wkEAt w c e) ins (hasTypeWkChain sig c w e wo d)
hasTypeWkChain sig c (WkLift w) e (WkChainLift wo) d = hasTypeWkChain sig (Succ c) w e wo d

-- | 'tyWk' along a 'WkOk'.
hasTypeWkOk ::
    forall {g'} {a}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    WkOk w g' g ->
    HasType sig g e a ->
    HasType sig g' (wkEAt w Zero e) (wkTyAt w Zero a)
hasTypeWkOk sig w g e wo = hasTypeWkChain sig Zero w e (wkOkChain w g wo)

-- | 'logicalLitBranchesWk' along a 'WkChain'.
logicalLitBranchesWkChain ::
    forall {g'} {g} {lvl} {ks} {t}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (es :: List Expr) ->
    WkChain c w g' g ->
    LogicalLitBranches sig g lvl ks es t ->
    LogicalLitBranches sig g' lvl ks (wkEsAt w c es) (wkTyAt w c t)
logicalLitBranchesWkChain _ _ WkId _ WkChainId d = d
logicalLitBranchesWkChain sig c (WkStep w) es (WkChainStep g1 wo ins) d =
    logicalLitBranchesWk sig c g1 (wkEsAt w c es) ins (logicalLitBranchesWkChain sig c w es wo d)
logicalLitBranchesWkChain sig c (WkLift w) es (WkChainLift wo) d = logicalLitBranchesWkChain sig (Succ c) w es wo d

-- | 'logicalLitBranchesWk' along a 'WkOk'.
logicalLitBranchesWkOk ::
    forall {g'} {lvl} {ks} {t}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (es :: List Expr) ->
    WkOk w g' g ->
    LogicalLitBranches sig g lvl ks es t ->
    LogicalLitBranches sig g' lvl ks (wkEsAt w Zero es) (wkTyAt w Zero t)
logicalLitBranchesWkOk sig w g es wo = logicalLitBranchesWkChain sig Zero w es (wkOkChain w g wo)

-- | 'logicalSlotsOkWk' along a 'WkChain'.
logicalSlotsOkWkChain ::
    forall {g'} {g}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Ty) ->
    WkChain c w g' g ->
    LogicalSlotsOk sig g slots xs kos es (tyArgs env) ->
    LogicalSlotsOk sig g' slots (wkTysAt w c xs) (wkRArgsAt w c kos) (wkEsAt w c es) (tyArgs (wkTysAt w c env))
logicalSlotsOkWkChain _ _ WkId _ _ _ _ _ WkChainId d = d
logicalSlotsOkWkChain sig c (WkStep w) slots xs kos es env (WkChainStep g1 wo ins) d =
    logicalSlotsOkWk sig c g1 slots (wkTysAt w c xs) (wkRArgsAt w c kos) (wkEsAt w c es) (wkTysAt w c env) ins (logicalSlotsOkWkChain sig c w slots xs kos es env wo d)
logicalSlotsOkWkChain sig c (WkLift w) slots xs kos es env (WkChainLift wo) d = logicalSlotsOkWkChain sig (Succ c) w slots xs kos es env wo d

-- | 'logicalSlotsOkWk' along a 'WkOk'.
logicalSlotsOkWkOk ::
    forall {g'}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Ty) ->
    WkOk w g' g ->
    LogicalSlotsOk sig g slots xs kos es (tyArgs env) ->
    LogicalSlotsOk sig g' slots (wkTysAt w Zero xs) (wkRArgsAt w Zero kos) (wkEsAt w Zero es) (tyArgs (wkTysAt w Zero env))
logicalSlotsOkWkOk sig w g slots xs kos es env wo = logicalSlotsOkWkChain sig Zero w slots xs kos es env (wkOkChain w g wo)

-- | 'logicalAltsOkWk' along a 'WkChain'.
logicalAltsOkWkChain ::
    forall {g'} {g}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    WkChain c w g' g ->
    LogicalAltsOk sig g q alts cs ts r ->
    LogicalAltsOk sig g' (wkTyAt w c q) (wkEsAt w c alts) cs (wkTysAt w c ts) (wkTyAt w c r)
logicalAltsOkWkChain _ _ WkId _ _ _ _ _ WkChainId d = d
logicalAltsOkWkChain sig c (WkStep w) q alts cs ts r (WkChainStep g1 wo ins) d =
    logicalAltsOkWk sig c g1 (wkTyAt w c q) (wkEsAt w c alts) cs (wkTysAt w c ts) (wkTyAt w c r) ins (logicalAltsOkWkChain sig c w q alts cs ts r wo d)
logicalAltsOkWkChain sig c (WkLift w) q alts cs ts r (WkChainLift wo) d = logicalAltsOkWkChain sig (Succ c) w q alts cs ts r wo d

-- | 'logicalAltsOkWk' along a 'WkOk'.
logicalAltsOkWkOk ::
    forall {g'}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    WkOk w g' g ->
    LogicalAltsOk sig g q alts cs ts r ->
    LogicalAltsOk sig g' (wkTyAt w Zero q) (wkEsAt w Zero alts) cs (wkTysAt w Zero ts) (wkTyAt w Zero r)
logicalAltsOkWkOk sig w g q alts cs ts r wo = logicalAltsOkWkChain sig Zero w q alts cs ts r (wkOkChain w g wo)

-- | 'logicalAltsROkWk' along a 'WkChain'.
logicalAltsROkWkChain ::
    forall {g'} {g} {d} {j}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (r :: Ty) ->
    WkChain c w g' g ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    LogicalAltsROk sig g' (wkTyAt w c q) (wkEsAt w c alts) cs (wkTysAt w c ts) (wkTyAt w c i) d j (wkTyAt w c r)
logicalAltsROkWkChain _ _ WkId _ _ _ _ _ _ WkChainId d = d
logicalAltsROkWkChain sig c (WkStep w) q alts cs ts i r (WkChainStep g1 wo ins) d =
    logicalAltsROkWk sig c g1 (wkTyAt w c q) (wkEsAt w c alts) cs (wkTysAt w c ts) (wkTyAt w c i) (wkTyAt w c r) ins (logicalAltsROkWkChain sig c w q alts cs ts i r wo d)
logicalAltsROkWkChain sig c (WkLift w) q alts cs ts i r (WkChainLift wo) d = logicalAltsROkWkChain sig (Succ c) w q alts cs ts i r wo d

-- | 'logicalAltsROkWk' along a 'WkOk'.
logicalAltsROkWkOk ::
    forall {g'} {d} {j}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (r :: Ty) ->
    WkOk w g' g ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    LogicalAltsROk sig g' (wkTyAt w Zero q) (wkEsAt w Zero alts) cs (wkTysAt w Zero ts) (wkTyAt w Zero i) d j (wkTyAt w Zero r)
logicalAltsROkWkOk sig w g q alts cs ts i r wo = logicalAltsROkWkChain sig Zero w q alts cs ts i r (wkOkChain w g wo)
