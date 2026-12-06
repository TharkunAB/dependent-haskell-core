{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Deep forcing of second-kernel derivations and compile-time acceptance.

Haskell is lazy, so a derivation value is evidence only when forced to full
normal form. The functions here traverse every premise of a derivation and
return its rule count ('Int'). 'accepts' runs 'DHCore.Dep.Check.checkClosed'
and forces both the signature derivation and the typing derivation, for use
inside the compile-time evaluator ("CompileTime").
-}
module DHCore.Dep.Force (
    accepts (..),
    derivSize (..),
    wfSigSize (..),
    coSize (..),
    rcoSize (..),
    kindSize (..),
    runtimeTypeSize (..),
    rolesOkSize (..),
) where

import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Family.Match
import DHCore.Dep.Family.Select (SelectedAt (..))
import DHCore.Dep.Fresh (
    FreshCo (..),
    FreshCos (..),
    FreshE (..),
    FreshEs (..),
    FreshK (..),
    FreshRArg (..),
    FreshRArgs (..),
    FreshRCo (..),
    FreshTy (..),
    FreshTys (..),
    Neq (..),
 )
import DHCore.Dep.Scoped (scopedKSize, scopedTySize)
import DHCore.Dep.Sig (FieldsOf (..))
import DHCore.Dep.Step (CastRValue (..), LamValue (..), PackedWitness (..), PrimFieldReduction (..), SameKindTag (..), Step (..), StepsTo, Value (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax (Expr (ELit))
import DHCore.Dep.Typing
import Data.Nat.Dependent (LE (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))

-- | Whether the second kernel accepts a closed expression, forcing both derivations.
accepts :: Sig -> Expr -> Bool
accepts sig e = case checkClosed sig e of
    Just (Checked ws _ d) -> wfSigSize ws > 0 && derivSize d > 0
    Nothing -> False

-- | Force a typing derivation and return its rule count.
derivSize :: HasType sig g e a -> Int
derivSize TyMatch = 1
derivSize (TyVar l) = 1 + entrySize l
derivSize (TyVarR l) = 1 + entrySize l
derivSize (TyVarTR l) = 1 + entrySize l
derivSize (TyLam ka db fr) = 1 + kindSize ka + derivSize db + freshTySize fr
derivSize (TyLamR ka kb db) = 1 + kindSize ka + kindSize kb + derivSize db
derivSize (TyApp df de) = 1 + derivSize df + derivSize de
derivSize (TyAppR df de) = 1 + derivSize df + derivSize de
derivSize (TyTLam wk kb db) = 1 + wfKindSize wk + kindSize kb + derivSize db
derivSize TyLit = 1
derivSize (TyTApp de kt) = 1 + derivSize de + kindSize kt
derivSize (TyCoLam k1 k2 kb db) = 1 + kindSize k1 + kindSize k2 + kindSize kb + derivSize db
derivSize (TyCoLamR k1 k2 kb db) = 1 + kindSize k1 + kindSize k2 + kindSize kb + derivSize db
derivSize (TyPack ks kw de) = 1 + kindSize ks + kindSize kw + derivSize de
derivSize (TyUnpack trk k p b) = trkSize trk + 1 + kindSize k + derivSize p + derivSize b
derivSize (TyPrivateField trk k orig cur tr) = trkSize trk + 1 + kindSize k + derivSize orig + derivSize cur + traceSize tr
derivSize (TyObservedCase _ _ k p q tr l ka kr arms) = 1 + kindSize k + derivSize p + derivSize q + traceSize tr + lookupSize l + kargsSize ka + runtimeTypeSize kr + altsOkSize arms
derivSize (TyObservedField obs q z tr) = 1 + observationSize obs + derivSize q + derivSize z + traceSize tr
derivSize (TyUnpackNested _ _ k p l ka kr arms) = 1 + kindSize k + derivSize p + lookupSize l + kargsSize ka + runtimeTypeSize kr + altsOkSize arms
derivSize (TyUnpackCase _ _ k p l ka kr arms) = 1 + kindSize k + derivSize p + lookupSize l + kargsSize ka + runtimeTypeSize kr + altsOkSize arms
derivSize (TyUnpackPack _ dp db) = 1 + derivSize dp + derivSize db
derivSize (TyCoApp df dco) = 1 + derivSize df + coSize dco
derivSize (TyCoAppR df dco) = 1 + derivSize df + rcoSize dco
derivSize (TyCastPrim de d) = 1 + derivSize de + coSize d
derivSize (TyCast de dco kt) = 1 + derivSize de + coSize dco + kindSize kt
derivSize (TyCastRPrim de d) = 1 + derivSize de + rcoSize d
derivSize (TyCastR de drco kt) = 1 + derivSize de + rcoSize drco + kindSize kt
derivSize (TyCon ld lc ka ok) = 1 + lookupSize ld + lookupSize lc + kargsSize ka + slotsOkSize ok
derivSize (TyCaseMatch de kr dm du) = 1 + derivSize de + runtimeTypeSize kr + derivSize dm + derivSize du
derivSize (TyCaseLit de result Refl ds df) = 1 + derivSize de + runtimeTypeSize result + litBranchesSize ds + derivSize df
derivSize (TyCase de ld ka kr ok) = 1 + derivSize de + lookupSize ld + kargsSize ka + runtimeTypeSize kr + altsOkSize ok
derivSize (TyCaseR de ki dco ld ka kr ok) =
    1 + derivSize de + kindSize ki + coSize dco + lookupSize ld + kargsSize ka + kindSize kr + altsROkSize ok
derivSize (TyLet ka de db fr) = 1 + kindSize ka + derivSize de + derivSize db + freshTySize fr
derivSize (TyFix ka de) = 1 + kindSize ka + derivSize de
derivSize (TyAbsurd dco ap kr) = 1 + coSize dco + apartSize ap + kindSize kr

-- | Force a signature well-formedness derivation.
wfSigSize :: WfSig sig -> Int
wfSigSize = wfDeclsSize

wfDeclsSize :: WfDecls sig ds -> Int
wfDeclsSize WfDeclsNil = 1
wfDeclsSize (WfDeclsCons wks cs ds) = 1 + wfKindsSize wks + wfConsSize cs + wfDeclsSize ds
wfDeclsSize (WfDeclsFamily wk Refl wr ds) = 1 + wfKindsSize wk + wfRulesSize wr + wfDeclsSize ds
wfDeclsSize (WfDeclsNew nw ds) = 1 + wfNewSize nw + wfDeclsSize ds

wfNewSize :: WfNew sig ks rep -> Int
wfNewSize (WfNew wks kr sc) = 1 + wfKindsSize wks + kindSize kr + scopedTySize sc

wfKindsSize :: WfKinds sig ps ks -> Int
wfKindsSize WfKindsNil = 1
wfKindsSize (WfKindsCons wk sc wks) = 1 + wfKindSize wk + scopedKSize sc + wfKindsSize wks

wfConsSize :: WfCons sig ks cs -> Int
wfConsSize WfConsNil = 1
wfConsSize (WfConsCons c cs) = 1 + wfConSize c + wfConsSize cs

wfConSize :: WfCon sig ks con -> Int
wfConSize (WfCon slots) = 1 + wfSlotsSize slots

wfSlotsSize :: WfSlots sig ps slots -> Int
wfSlotsSize WfSlotsNil = 1
wfSlotsSize (WfSlotsEx wk sc rest) = 1 + wfKindSize wk + scopedKSize sc + wfSlotsSize rest
wfSlotsSize (WfSlotsEq kl kr fl fr rest) = 1 + kindSize kl + kindSize kr + scopedTySize fl + scopedTySize fr + wfSlotsSize rest
wfSlotsSize (WfSlotsEqR kl kr fl fr rest) = 1 + kindSize kl + kindSize kr + scopedTySize fl + scopedTySize fr + wfSlotsSize rest
wfSlotsSize (WfSlotsPrim rest) = 1 + wfSlotsSize rest
wfSlotsSize (WfSlotsField kf sc rest) = 1 + kindSize kf + scopedTySize sc + wfSlotsSize rest
wfSlotsSize (WfSlotsFieldR kf sc rest) = 1 + kindSize kf + scopedTySize sc + wfSlotsSize rest

-- | Force a kinding derivation.
runtimeTypeSize :: RuntimeType sig g r -> Int
runtimeTypeSize (LiftedResult kr) = 1 + kindSize kr
runtimeTypeSize PrimitiveResult = 1

litBranchesSize :: LitBranches sig g ks es t -> Int
litBranchesSize LBNil = 1
litBranchesSize (LBCons de ds) = 1 + derivSize de + litBranchesSize ds

kindSize :: HasKind sig g t k -> Int
kindSize (KVarT l) = 1 + entrySize l
kindSize (KVarTR l) = 1 + entrySize l
kindSize (KVarR l) = 1 + entrySize l
kindSize (KVarO l) = 1 + entrySize l
kindSize KMatchability = 1
kindSize (KArr km a b) = 1 + kindSize km + kindSize a + kindSize b
kindSize (KAll km wk b) = 1 + kindSize km + wfKindSize wk + kindSize b
kindSize (KExists wk b) = 1 + wfKindSize wk + kindSize b
kindSize (KPi Refl a b) = 1 + kindSize a + kindSize b
kindSize (KCoArr k1 k2 b) = 1 + kindSize k1 + kindSize k2 + kindSize b
kindSize (KCoArrR k1 k2 b) = 1 + kindSize k1 + kindSize k2 + kindSize b
kindSize (KHidden trk p) = trkSize trk + 1 + derivSize p
kindSize (KFamily l ka) = 1 + lookupSize l + kargsSize ka
kindSize (KCon l) = 1 + lookupSize l
kindSize KPrim = 1
kindSize (KArrPrim km ka) = 1 + kindSize km + kindSize ka
kindSize (KApp hf ha trk) = 1 + kindSize hf + kindSize ha + trkSize trk
kindSize (KCast ht hr) = 1 + kindSize ht + rcoSize hr
kindSize (KPro ld ka lc fo kf) = 1 + lookupSize ld + kargsSize ka + lookupSize lc + fieldsOfSize fo + kfieldsSize kf
kindSize (KTm de Refl) = 1 + derivSize de

trkSize :: TypeRetKind k -> Int
trkSize TRKType = 1
trkSize TRKFun = 1

kargsSize :: KArgs sig g ts ks env -> Int
kargsSize KArgsNil = 1
kargsSize (KArgsCons k ks) = 1 + kindSize k + kargsSize ks

kfieldsSize :: KFields sig g ts fs -> Int
kfieldsSize KFieldsNil = 1
kfieldsSize (KFieldsCons k ks) = 1 + kindSize k + kfieldsSize ks

-- | Force a nominal coercion derivation.
coSize :: CoHas sig g co t1 t2 -> Int
coSize CRefl = 1
coSize (CSym d) = 1 + coSize d
coSize (CTrans d1 d2) = 1 + coSize d1 + coSize d2
coSize (CVar l) = 1 + entrySize l
coSize (CFamily l li ka chosen) = 1 + lookupSize l + lookupSize li + kargsSize ka + selectSize chosen
coSize (CFamilyCong l ds ka kb) = 1 + lookupSize l + coArgsSize ds + kargsSize ka + kargsSize kb
coSize (CCon args) = 1 + coArgsSize args
coSize (CApp c1 c2 k1 k2) = 1 + coSize c1 + coSize c2 + kindSize k1 + kindSize k2
coSize (CAppL h1 h2 c) = 1 + matchHeadSize h1 + matchHeadSize h2 + coSize c
coSize (CAppR h1 h2 c) = 1 + matchHeadSize h1 + matchHeadSize h2 + coSize c
coSize (CPro args) = 1 + coArgsSize args
coSize (CStep st de) = 1 + stepSize st + derivSize de
coSize (CNthCon d Refl Refl l1 l2) = 1 + coSize d + lookupSize l1 + lookupSize l2
coSize (CNthPro d l1 l2) = 1 + coSize d + lookupSize l1 + lookupSize l2
coSize (CField d Refl Refl ld lc sa ok Refl Refl) =
    1 + coSize d + lookupSize ld + lookupSize lc + slotAtSize sa + slotsOkSize ok
coSize (CCaseR i r s ks dl du) = 1 + coSize i + coSize r + coSize s + coArgsSize ks + derivSize dl + derivSize du
coSize (CCase r s ks dl du) = 1 + coSize r + coSize s + coArgsSize ks + derivSize dl + derivSize du
coSize (CCall args) = 1 + coArgsSize args
coSize (CArr km d1 d2) = 1 + kindSize km + coSize d1 + coSize d2
coSize (CAllFunBody df kl kh) = 1 + coSize df + kindSize kl + kindSize kh
coSize (CAllIndexDom df kr kl kh) = 1 + coSize df + kindSize kr + kindSize kl + kindSize kh
coSize (CAllFunFlag df kr kl kh) = 1 + coSize df + kindSize kr + kindSize kl + kindSize kh
coSize (CAll km wk d) = 1 + kindSize km + wfKindSize wk + coSize d
coSize (CExists d h1 h2) = 1 + coSize d + kindSize h1 + kindSize h2
coSize (CPi v ka k1 k2 d) = 1 + sameRetVisSize v + kindSize ka + kindSize k1 + kindSize k2 + coSize d
coSize (CPiD v d1 ka1 ka2 k1 k2 d2) = 1 + sameRetVisSize v + coSize d1 + kindSize ka1 + kindSize ka2 + kindSize k1 + kindSize k2 + coSize d2
coSize (CPiDom d) = 1 + coSize d
coSize (CDom v1 v2 d) = 1 + funViewSize v1 + funViewSize v2 + coSize d
coSize (CCod d) = 1 + coSize d
coSize (CInst d darg kt1 kt2) = 1 + coSize d + coSize darg + kindSize kt1 + kindSize kt2
coSize (CInstR d darg kt1 kt2) = 1 + coSize d + coSize darg + kindSize kt1 + kindSize kt2
coSize (CCoInst d d1 d2) = 1 + coSize d + coSize d1 + coSize d2
coSize (CGReflFun kt) = 1 + kindSize kt
coSize (CGRefl kt d) = 1 + kindSize kt + coSize d
coSize (CFieldR dr Refl Refl ld lc Refl sa ok Refl Refl) =
    1 + rcoSize dr + lookupSize ld + lookupSize lc + slotAtSize sa + slotsOkSize ok
coSize (CCoArrL dr) = 1 + rcoSize dr
coSize (CCoArrR dr) = 1 + rcoSize dr
coSize (CAllDom dr) = 1 + rcoSize dr

coArgsSize :: CoArgs sig g kos ts1 ts2 -> Int
coArgsSize CoArgsNil = 1
coArgsSize (CoArgsCons c cs) = 1 + coSize c + coArgsSize cs

-- | Force a representational coercion derivation.
rcoSize :: RCoHas sig g rco t1 t2 -> Int
rcoSize (RCReplay trk seen p q kw tr) = trkSize trk + 1 + observationSize seen + derivSize p + derivSize q + kindSize kw + traceSize tr
rcoSize (RCPackKind v dp kt dc) = 1 + valueSize v + derivSize dp + kindSize kt + rcoSize dc
rcoSize (RCPackField v dp kt dc) = 1 + valueSize v + derivSize dp + kindSize kt + rcoSize dc
rcoSize RCRefl = 1
rcoSize (RCVar l) = 1 + entrySize l
rcoSize (RCCoArrLR d) = 1 + rcoSize d
rcoSize (RCCoArrRR d) = 1 + rcoSize d
rcoSize (RCSym d) = 1 + rcoSize d
rcoSize (RCTrans d1 d2) = 1 + rcoSize d1 + rcoSize d2
rcoSize (RCSub d) = 1 + coSize d
rcoSize (RCNew l ka) = 1 + lookupSize l + kargsSize ka
rcoSize (RCArr km d1 d2) = 1 + kindSize km + rcoSize d1 + rcoSize d2
rcoSize (RCAll km wk d) = 1 + kindSize km + wfKindSize wk + rcoSize d
rcoSize (RCExists d h1 h2) = 1 + rcoSize d + kindSize h1 + kindSize h2
rcoSize (RCPi origin ka k1 k2 d) = origin `seq` (1) + kindSize ka + kindSize k1 + kindSize k2 + rcoSize d
rcoSize (RCPiD origin d1 ka1 ka2 k1 k2 d2) = origin `seq` (1) + coSize d1 + kindSize ka1 + kindSize ka2 + kindSize k1 + kindSize k2 + rcoSize d2
rcoSize (RCCon rs l args) = 1 + rolesOkSize rs + lookupSize l + rcoArgsSize args
rcoSize (RCApp r c k1 k2) = 1 + rcoSize r + coSize c + kindSize k1 + kindSize k2
rcoSize (RCFunDom v1 v2 d) = 1 + funViewSize v1 + funViewSize v2 + rcoSize d
rcoSize (RCFunInst v1 v2 d de) = 1 + funViewSize v1 + funViewSize v2 + rcoSize d + derivSize de
rcoSize (RCDom d) = 1 + rcoSize d
rcoSize (RCCod d) = 1 + rcoSize d
rcoSize (RCInst d kt) = 1 + rcoSize d + kindSize kt
rcoSize (RCInstK d kt) = 1 + rcoSize d + kindSize kt
rcoSize (RCInstArr d kt) = 1 + rcoSize d + kindSize kt
rcoSize (RCPiDom d) = 1 + rcoSize d
rcoSize (RCInstR d de) = 1 + rcoSize d + derivSize de
rcoSize (RCCoInst d dco) = 1 + rcoSize d + coSize dco
rcoSize (RCCoInstR d dco) = 1 + rcoSize d + rcoSize dco
rcoSize (RCField dr Refl Refl ld lc Refl sa ok Refl Refl) =
    1 + rcoSize dr + lookupSize ld + lookupSize lc + slotAtSize sa + slotsOkSize ok

rcoArgsSize :: RCoArgs sig g rargs rs ts1 ts2 -> Int
rcoArgsSize RCoArgsNil = 1
rcoArgsSize (RCoArgsNom c rest) = 1 + coSize c + rcoArgsSize rest
rcoArgsSize (RCoArgsRep r rest) = 1 + rcoSize r + rcoArgsSize rest
rcoArgsSize (RCoArgsPhant rest) = 1 + rcoArgsSize rest

slotsOkSize :: SlotsOk sig g slots xs kos es env -> Int
slotsOkSize SlotsNil = 1
slotsOkSize (SlotsEx k rest) = 1 + kindSize k + slotsOkSize rest
slotsOkSize (SlotsEq c rest) = 1 + coSize c + slotsOkSize rest
slotsOkSize (SlotsEqR c rest) = 1 + rcoSize c + slotsOkSize rest
slotsOkSize (SlotsField d rest) = 1 + derivSize d + slotsOkSize rest
slotsOkSize (SlotsPrim d rest) = 1 + derivSize d + slotsOkSize rest
slotsOkSize (SlotsFieldR d rest) = 1 + derivSize d + slotsOkSize rest

altsOkSize :: AltsOk sig g alts cs ts r -> Int
altsOkSize AltsNil = 1
altsOkSize (AltsCons d rest) = 1 + derivSize d + altsOkSize rest

altsROkSize :: AltsROk sig g alts cs ts i d j r -> Int
altsROkSize AltsRNil = 1
altsROkSize (AltsRCons fo d rest) = 1 + fieldsOfSize fo + derivSize d + altsROkSize rest

wfKindSize :: WfKind sig g k -> Int
wfKindSize WfKType = 1
wfKindSize WfKPrimIndex = 1
wfKindSize (WfKTy ka) = 1 + kindSize ka
wfKindSize (WfKFun km w1 w2 trk) = 1 + kindSize km + wfKindSize w1 + wfKindSize w2 + trkSize trk

rolesOkSize :: RolesOk sig rt ds rts -> Int
rolesOkSize RolesNil = 1
rolesOkSize (RolesDecl rks rc rest) = 1 + roleKindsSize rks + roleConsSize rc + rolesOkSize rest
rolesOkSize (RolesFamily rest) = 1 + rolesOkSize rest
rolesOkSize (RolesNew rks rty rest) = 1 + roleKindsSize rks + roleTySize rty + rolesOkSize rest

roleKindsSize :: RoleKinds rt rs ks rsRev -> Int
roleKindsSize RKNil = 1
roleKindsSize (RKCons rk rest) = 1 + roleKindSize rk + roleKindsSize rest

roleConsSize :: RoleCons rt rs cs -> Int
roleConsSize RCNil = 1
roleConsSize (RCCons sl rest) = 1 + roleSlotsSize sl + roleConsSize rest

roleSlotsSize :: RoleSlots rt rs slots -> Int
roleSlotsSize RSNil = 1
roleSlotsSize (RSEx rk rest) = 1 + roleKindSize rk + roleSlotsSize rest
roleSlotsSize (RSEq r1 r2 rest) = 1 + roleTySize r1 + roleTySize r2 + roleSlotsSize rest
roleSlotsSize (RSEqR r1 r2 rest) = 1 + roleTySize r1 + roleTySize r2 + roleSlotsSize rest
roleSlotsSize (RSPrim rest) = 1 + roleSlotsSize rest
roleSlotsSize (RSField rf rest) = 1 + roleTySize rf + roleSlotsSize rest
roleSlotsSize (RSFieldR rf rest) = 1 + roleTySize rf + roleSlotsSize rest

roleKindSize :: RoleKind rt rs k -> Int
roleKindSize RKType = 1
roleKindSize RKUnboxed = 1
roleKindSize (RKTy ra) = 1 + roleTySize ra
roleKindSize (RKFun km r1 r2) = 1 + roleTySize km + roleKindSize r1 + roleKindSize r2

roleTySize :: RoleTy rt rs t req -> Int
roleTySize RTPhant = 1
roleTySize RTMatchability = 1
roleTySize (RTVar l ge) = 1 + lookupSize l + roleGeSize ge
roleTySize (RTArr km a b) = 1 + roleTySize km + roleTySize a + roleTySize b
roleTySize (RTAll km rk b) = 1 + roleTySize km + roleKindSize rk + roleTySize b
roleTySize (RTExists rk b) = 1 + roleKindSize rk + roleTySize b
roleTySize (RTPi a b) = 1 + roleTySize a + roleTySize b
roleTySize (RTCoArr a b c) = 1 + roleTySize a + roleTySize b + roleTySize c
roleTySize (RTCoArrR a b c) = 1 + roleTySize a + roleTySize b + roleTySize c
roleTySize RTCon = 1
roleTySize RTPrim = 1
roleTySize (RTApp rf ra) = 1 + roleTySize rf + roleTySize ra
roleTySize (RTDApp l args) = 1 + lookupSize l + roleArgsSize args
roleTySize (RTCast rt0) = 1 + roleTySize rt0
roleTySize (RTFamily rs) = 1 + roleTysSize rs
roleTySize (RTPro ts fs) = 1 + roleTysSize ts + roleTysSize fs
roleTySize (RTHidden p) = 1 + roleExprSize p
roleTySize (RTTm re) = 1 + roleExprSize re

roleExprSize :: RoleExpr rt rs e -> Int
roleExprSize REMatch = 1
roleExprSize (REVar l ge) = 1 + lookupSize l + roleGeSize ge
roleExprSize (RELam b) = 1 + roleExprSize b
roleExprSize (RELamR b) = 1 + roleExprSize b
roleExprSize (REApp f a) = 1 + roleExprSize f + roleExprSize a
roleExprSize (RETLam b) = 1 + roleExprSize b
roleExprSize (RETApp e t) = 1 + roleExprSize e + roleTySize t
roleExprSize (RECoLam b) = 1 + roleExprSize b
roleExprSize (RECoLamR b) = 1 + roleExprSize b
roleExprSize (REPack w e) = 1 + roleTySize w + roleExprSize e
roleExprSize (REUnpack p b) = 1 + roleExprSize p + roleExprSize b
roleExprSize (REObservedCase p q a) = 1 + roleExprSize p + roleExprSize q + roleExprsSize a
roleExprSize (REObservedField q) = 1 + roleExprSize q
roleExprSize (REPrivateField p) = 1 + roleExprSize p
roleExprSize (REUnpackNested p a) = 1 + roleExprSize p + roleExprsSize a
roleExprSize (REUnpackCase p a) = 1 + roleExprSize p + roleExprsSize a
roleExprSize (REUnpackPack w e body) = 1 + roleTySize w + roleExprSize e + roleExprSize body
roleExprSize (RECoApp f) = 1 + roleExprSize f
roleExprSize (RECoAppR f) = 1 + roleExprSize f
roleExprSize (RECast e) = 1 + roleExprSize e
roleExprSize (RECastR e) = 1 + roleExprSize e
roleExprSize (RECon xs es) = 1 + roleTysSize xs + roleExprsSize es
roleExprSize (RECaseMatch re rm ru) = 1 + roleExprSize re + roleExprSize rm + roleExprSize ru
roleExprSize (RECaseLit de ds df) = 1 + roleExprSize de + roleExprsSize ds + roleExprSize df
roleExprSize (RECase e alts) = 1 + roleExprSize e + roleExprsSize alts
roleExprSize (RECaseR e alts) = 1 + roleExprSize e + roleExprsSize alts
roleExprSize (RELet a b) = 1 + roleExprSize a + roleExprSize b
roleExprSize (REFix e) = 1 + roleExprSize e
roleExprSize (RETy t) = 1 + roleTySize t
roleExprSize REAbsurd = 1
roleExprSize RELit = 1

roleExprsSize :: RoleExprs rt rs es -> Int
roleExprsSize REsNil = 1
roleExprsSize (REsCons e rest) = 1 + roleExprSize e + roleExprsSize rest

roleArgsSize :: RoleArgs rt rs us drs req -> Int
roleArgsSize RANil = 1
roleArgsSize (RACons a rest) = 1 + roleTySize a + roleArgsSize rest

roleTysSize :: RoleTys rt rs us req -> Int
roleTysSize RTysNil = 1
roleTysSize (RTysCons a rest) = 1 + roleTySize a + roleTysSize rest

roleGeSize :: RoleGe r req -> Int
roleGeSize RGPhant = 1
roleGeSize RGRep = 1
roleGeSize RGNom = 1

readySize :: FieldsReady lit ord es -> Int
readySize ReadyEnd = 1
readySize (ReadyLazy t rest) = t `seq` (1 + readySize rest)
readySize (ReadyErased t rest) = t `seq` (1 + readySize rest)
readySize (ReadyPrim rest) = 1 + readySize rest

fieldStepSize :: FieldStep ELit (PrimFieldReduction sig g) ord es fs -> Int
fieldStepSize (FieldHere (FieldReduces st)) = 1 + stepSize st
fieldStepSize (FieldHere (FieldDropsCast dr)) = 1 + rcoSize dr
fieldStepSize (FieldPastLazy t rest) = t `seq` (1 + fieldStepSize rest)
fieldStepSize (FieldPastErased t rest) = t `seq` (1 + fieldStepSize rest)
fieldStepSize (FieldPastPrim rest) = 1 + fieldStepSize rest

sameKindTagSize :: SameKindTag k1 k2 -> Int
sameKindTagSize SKType = 1
sameKindTagSize SKUnboxed = 1
sameKindTagSize SKTy = 1
sameKindTagSize SKFun = 1

stepSize :: Step sig g e e' -> Int
stepSize (SConField field) = 1 + fieldStepSize field
stepSize SBeta = 1
stepSize SBetaR = 1
stepSize STBeta = 1
stepSize SCoBeta = 1
stepSize SCoBetaR = 1
stepSize (SAppL st) = 1 + stepSize st
stepSize (STAppL st) = 1 + stepSize st
stepSize (SCoAppL st) = 1 + stepSize st
stepSize (SCoAppLR st) = 1 + stepSize st
stepSize (SPackCong st) = 1 + stepSize st
stepSize SCastMatch = 1
stepSize SCastLit = 1
stepSize (SCastPack v) = 1 + valueSize v
stepSize (SCastCong st) = 1 + stepSize st
stepSize (SCastLam lv) = 1 + lamValSize lv
stepSize (SCastCon ready dc Refl) = 1 + readySize ready + coSize dc
stepSize (SPush ready dc Refl) = 1 + readySize ready + coSize dc
stepSize (SCastNomR crv) = 1 + castRValSize crv
stepSize (SCastRCong st) = 1 + stepSize st
stepSize (SCastRTrans crv) = 1 + castRValSize crv
stepSize (SPushRCon ready dr Refl) = 1 + readySize ready + rcoSize dr
stepSize SPushRApp = 1
stepSize SPushRAppR = 1
stepSize (SPushRTApp dr) = 1 + rcoSize dr
stepSize (SPushRTAppK dr) = 1 + rcoSize dr
stepSize (SPushRTAppArr dr) = 1 + rcoSize dr
stepSize SPushRCoApp = 1
stepSize SPushRCoAppR = 1
stepSize (SCaseMatchScrut st) = 1 + stepSize st
stepSize SCaseMatchM = 1
stepSize SCaseMatchU = 1
stepSize SCaseMatchCastM = 1
stepSize SCaseMatchCastU = 1
stepSize (SCaseLitScrut st) = 1 + stepSize st
stepSize SLitCase = 1
stepSize (SLitCaseCast dr) = 1 + rcoSize dr
stepSize (SCaseScrut st) = 1 + stepSize st
stepSize (SCase ready l) = 1 + readySize ready + lookupSize l
stepSize (SCaseRScrut st) = 1 + stepSize st
stepSize (SCaseR ready l) = 1 + readySize ready + lookupSize l
stepSize SLet = 1
stepSize (SUnpack trk) = 1 + trkSize trk
stepSize (SSuspendScrut st) = 1 + stepSize st
stepSize (SSuspendPack trk v) = trkSize trk + 1 + valueSize v
stepSize (SSuspendCast trk v tags) = trkSize trk + 1 + valueSize v + sameKindTagSize tags
stepSize (SObservedScrut s) = 1 + stepSize s
stepSize (SObservedFieldScrut s) = 1 + stepSize s
stepSize (SNestedScrut s) = 1 + stepSize s
stepSize (SOpenCaseScrut s) = 1 + stepSize s
stepSize (SObservedPack v) = 1 + valueSize v
stepSize (SObservedFieldPack v) = 1 + valueSize v
stepSize (SNestedPack v) = 1 + valueSize v
stepSize (SOpenCasePack v) = 1 + valueSize v
stepSize (SObservedCast v tags) = 1 + valueSize v + sameKindTagSize tags
stepSize (SObservedFieldCast v tags) = 1 + valueSize v + sameKindTagSize tags
stepSize (SNestedCast v tags) = 1 + valueSize v + sameKindTagSize tags
stepSize (SOpenCaseCast v tags) = 1 + valueSize v + sameKindTagSize tags
stepSize SUnpackPack = 1
stepSize SFix = 1

lamValSize :: LamValue e -> Int
lamValSize LVLam = 1
lamValSize LVLamR = 1
lamValSize LVTLam = 1
lamValSize LVCoLam = 1
lamValSize LVCoLamR = 1

-- | Force the value evidence carried by a package cast.
valueSize :: Value sig g e -> Int
valueSize VMatch = 1
valueSize VLit = 1
valueSize VLam = 1
valueSize VLamR = 1
valueSize VTLam = 1
valueSize VCoLam = 1
valueSize VCoLamR = 1
valueSize (VCon ready) = 1 + readySize ready
valueSize (VPack v) = 1 + valueSize v
valueSize (VCastR crv) = 1 + castRValSize crv

castRValSize :: CastRValue sig g v rco -> Int
castRValSize (CRVLam lv) = 1 + lamValSize lv
castRValSize CRVMatch = 1
castRValSize CRVLit = 1
castRValSize (CRVPack v) = 1 + valueSize v
castRValSize (CRVNew ready neq dr Refl) = 1 + readySize ready + neqSize neq + rcoSize dr
castRValSize (CRVCast ready dr Refl) = 1 + readySize ready + rcoSize dr

slotAtSize :: SlotAt slots k f r -> Int
slotAtSize SAExKHere = 1
slotAtSize SAExArrHere = 1
slotAtSize (SAExTThere rest) = 1 + slotAtSize rest
slotAtSize (SAExUThere rest) = 1 + slotAtSize rest
slotAtSize (SAExKThere rest) = 1 + slotAtSize rest
slotAtSize (SAExArrThere rest) = 1 + slotAtSize rest
slotAtSize SAEqL = 1
slotAtSize SAEqLRep = 1
slotAtSize SAEqR = 1
slotAtSize SAEqRRep = 1
slotAtSize (SAEqThere rest) = 1 + slotAtSize rest
slotAtSize (SAEqThereRep rest) = 1 + slotAtSize rest
slotAtSize SAFieldHere = 1
slotAtSize (SAFieldThere rest) = 1 + slotAtSize rest
slotAtSize (SAPrimThere rest) = 1 + slotAtSize rest
slotAtSize SAFieldRHere = 1
slotAtSize (SAFieldRThere rest) = 1 + slotAtSize rest

-- | Force the evidence for a nominal application projection.
matchHeadSize :: MatchHead sig g f -> Int
matchHeadSize (MHRigid h) = 1 + rigidHeadSize h
matchHeadSize (MHTyped hk) = 1 + kindSize hk

-- | Force the evidence that a type has an algebraic head.
rigidHeadSize :: RigidHead f -> Int
rigidHeadSize RigidCon = 1
rigidHeadSize (RigidApp h) = 1 + rigidHeadSize h

tyHeadSize :: TyHead t h -> Int
tyHeadSize THMatchability = 1
tyHeadSize THArr = 1
tyHeadSize THAll = 1
tyHeadSize THPi = 1
tyHeadSize THCoArr = 1
tyHeadSize THCoArrR = 1
tyHeadSize THCon = 1
tyHeadSize THPrim = 1
tyHeadSize THPro = 1
tyHeadSize (THApp h) = 1 + rigidHeadSize h
tyHeadSize THExists = 1

apartSize :: Apart t1 t2 -> Int
apartSize (ApartLit Refl (Left Refl)) = 1
apartSize (ApartLit Refl (Right Refl)) = 1
apartSize (ApartMatch n) = 1 + neqSize n
apartSize (ApartArrMatch n) = 1 + neqSize n
apartSize (ApartPro n) = 1 + neqSize n
apartSize (ApartCon n) = 1 + neqSize n
apartSize (ApartHead h1 h2 n) = 1 + tyHeadSize h1 + tyHeadSize h2 + neqSize n

fieldsOfSize :: FieldsOf slots fs -> Int
fieldsOfSize FieldsOfNil = 1
fieldsOfSize (FieldsOfCons rest) = 1 + fieldsOfSize rest

freshKSize :: FreshK x k -> Int
freshKSize FKKType = 1
freshKSize FKKUnboxed = 1
freshKSize (FKKTy a) = 1 + freshTySize a
freshKSize (FKKFun km k1 k2) = 1 + freshTySize km + freshKSize k1 + freshKSize k2

freshTySize :: FreshTy x t -> Int
freshTySize FTyTMatchability = 1
freshTySize (FTyVar n) = 1 + neqSize n
freshTySize (FTyTArr km a b) = 1 + freshTySize km + freshTySize a + freshTySize b
freshTySize (FTyTExists k b) = 1 + freshKSize k + freshTySize b
freshTySize (FTyTAll km k b) = 1 + freshTySize km + freshKSize k + freshTySize b
freshTySize (FTyTPi a b) = 1 + freshTySize a + freshTySize b
freshTySize (FTyTCoArr a b c) = 1 + freshTySize a + freshTySize b + freshTySize c
freshTySize (FTyTCoArrR a b c) = 1 + freshTySize a + freshTySize b + freshTySize c
freshTySize FTyTCon = 1
freshTySize FTyTPrim = 1
freshTySize (FTyTApp f a) = 1 + freshTySize f + freshTySize a
freshTySize (FTyTCast t r) = 1 + freshTySize t + freshRCoSize r
freshTySize (FTyTCo c) = 1 + freshCoSize c
freshTySize (FTyTHidden p) = 1 + freshESize p
freshTySize (FTyTFam ts) = 1 + freshTysSize ts
freshTySize (FTyTPro ts fs) = 1 + freshTysSize ts + freshTysSize fs
freshTySize (FTyTTm e) = 1 + freshESize e

freshTysSize :: FreshTys x ts -> Int
freshTysSize TysNil = 1
freshTysSize (TysCons t ts) = 1 + freshTySize t + freshTysSize ts

freshCoSize :: FreshCo x c -> Int
freshCoSize (FCoVar n) = 1 + neqSize n
freshCoSize (FCoCoRefl t) = 1 + freshTySize t
freshCoSize (FCoCoSym c) = 1 + freshCoSize c
freshCoSize (FCoCoTrans c1 c2) = 1 + freshCoSize c1 + freshCoSize c2
freshCoSize (FCoCoFamily ts as) = 1 + freshTysSize ts + freshTysSize as
freshCoSize (FCoCoFamilyCong cs) = 1 + freshCosSize cs
freshCoSize (FCoCoCon cs) = 1 + freshCosSize cs
freshCoSize (FCoCoApp c1 c2) = 1 + freshCoSize c1 + freshCoSize c2
freshCoSize (FCoCoAppL c) = 1 + freshCoSize c
freshCoSize (FCoCoAppR c) = 1 + freshCoSize c
freshCoSize (FCoCoPro ts cs) = 1 + freshTysSize ts + freshCosSize cs
freshCoSize (FCoCoStep e1 e2) = 1 + freshESize e1 + freshESize e2
freshCoSize (FCoCoNth c) = 1 + freshCoSize c
freshCoSize (FCoCoField xs kos es c) = 1 + freshTysSize xs + freshRArgsSize kos + freshEsSize es + freshCoSize c
freshCoSize (FCoCoCaseR i k1 k2 r s ks) = 1 + freshCoSize i + freshCoSize k1 + freshCoSize k2 + freshCoSize r + freshCoSize s + freshCosSize ks
freshCoSize (FCoCoCase r s ks) = 1 + freshCoSize r + freshCoSize s + freshCosSize ks
freshCoSize (FCoCoCall f cs) = 1 + freshESize f + freshCosSize cs
freshCoSize (FCoCoFieldR xs kos es rc) = 1 + freshTysSize xs + freshRArgsSize kos + freshEsSize es + freshRCoSize rc
freshCoSize (FCoCoCoArrL rc) = 1 + freshRCoSize rc
freshCoSize (FCoCoCoArrR rc) = 1 + freshRCoSize rc
freshCoSize (FCoCoAllDom rc) = 1 + freshRCoSize rc
freshCoSize (FCoCoArr km c1 c2) = 1 + freshTySize km + freshCoSize c1 + freshCoSize c2
freshCoSize (FCoCoExists c) = 1 + freshCoSize c
freshCoSize (FCoCoAllFunBody m f a b r) = 1 + freshTySize m + freshCoSize f + freshKSize a + freshKSize b + freshTySize r
freshCoSize (FCoCoAllIndexDom mf m c r) = 1 + freshTySize mf + freshTySize m + freshCoSize c + freshTySize r
freshCoSize (FCoCoAllFunFlag m f a b r) = 1 + freshTySize m + freshCoSize f + freshKSize a + freshKSize b + freshTySize r
freshCoSize (FCoCoAll km k c) = 1 + freshTySize km + freshKSize k + freshCoSize c
freshCoSize (FCoCoPi a c) = 1 + freshTySize a + freshCoSize c
freshCoSize (FCoCoPiD c1 c2) = 1 + freshCoSize c1 + freshCoSize c2
freshCoSize (FCoCoPiDom c) = 1 + freshCoSize c
freshCoSize (FCoCoDom c) = 1 + freshCoSize c
freshCoSize (FCoCoCod c) = 1 + freshCoSize c
freshCoSize (FCoCoInst c arg) = 1 + freshCoSize c + freshCoSize arg
freshCoSize (FCoCoInstR c arg) = 1 + freshCoSize c + freshCoSize arg
freshCoSize (FCoCoCoInst c c1 c2) = 1 + freshCoSize c + freshCoSize c1 + freshCoSize c2
freshCoSize (FCoCoGReflFun t c) = 1 + freshTySize t + freshRCoSize c
freshCoSize (FCoCoGRefl t c) = 1 + freshTySize t + freshCoSize c

freshCosSize :: FreshCos x cs -> Int
freshCosSize CosNil = 1
freshCosSize (CosCons c cs) = 1 + freshCoSize c + freshCosSize cs

freshRCoSize :: FreshRCo x rc -> Int
freshRCoSize (FRCoVar n) = 1 + neqSize n
freshRCoSize (FRCoRCoRCoArrL p) = 1 + freshRCoSize p
freshRCoSize (FRCoRCoRCoArrR p) = 1 + freshRCoSize p
freshRCoSize (FRCoRCoRCoInst p q) = 1 + freshRCoSize p + freshRCoSize q
freshRCoSize (FRCoRCoReplay a b p q) = 1 + freshTySize a + freshTySize b + freshESize p + freshESize q
freshRCoSize (FRCoRCoPackPush l r p co) = 1 + freshTySize l + freshTySize r + freshESize p + freshRCoSize co
freshRCoSize (FRCoRCoRefl t) = 1 + freshTySize t
freshRCoSize (FRCoRCoSym r) = 1 + freshRCoSize r
freshRCoSize (FRCoRCoTrans r1 r2) = 1 + freshRCoSize r1 + freshRCoSize r2
freshRCoSize (FRCoRCoSub c) = 1 + freshCoSize c
freshRCoSize (FRCoRCoNew ts) = 1 + freshTysSize ts
freshRCoSize (FRCoRCoArr km r1 r2) = 1 + freshTySize km + freshRCoSize r1 + freshRCoSize r2
freshRCoSize (FRCoRCoExists c) = 1 + freshRCoSize c
freshRCoSize (FRCoRCoAll km k r) = 1 + freshTySize km + freshKSize k + freshRCoSize r
freshRCoSize (FRCoRCoPi a r) = 1 + freshTySize a + freshRCoSize r
freshRCoSize (FRCoRCoPiD r1 r2) = 1 + freshCoSize r1 + freshRCoSize r2
freshRCoSize (FRCoRCoCon as) = 1 + freshRArgsSize as
freshRCoSize (FRCoRCoApp r c) = 1 + freshRCoSize r + freshCoSize c
freshRCoSize (FRCoRCoFunDom r) = 1 + freshRCoSize r
freshRCoSize (FRCoRCoFunInst r e) = 1 + freshRCoSize r + freshESize e
freshRCoSize (FRCoRCoDom r) = 1 + freshRCoSize r
freshRCoSize (FRCoRCoCod r) = 1 + freshRCoSize r
freshRCoSize (FRCoRCoInst r t) = 1 + freshRCoSize r + freshTySize t
freshRCoSize (FRCoRCoInstK r t) = 1 + freshRCoSize r + freshTySize t
freshRCoSize (FRCoRCoInstArr r t) = 1 + freshRCoSize r + freshTySize t
freshRCoSize (FRCoRCoPiDom r) = 1 + freshRCoSize r
freshRCoSize (FRCoRCoInstR r e) = 1 + freshRCoSize r + freshESize e
freshRCoSize (FRCoRCoCoInst r c) = 1 + freshRCoSize r + freshCoSize c
freshRCoSize (FRCoRCoField xs kos es r) = 1 + freshTysSize xs + freshRArgsSize kos + freshEsSize es + freshRCoSize r

freshRArgsSize :: FreshRArgs x as -> Int
freshRArgsSize RArgsNil = 1
freshRArgsSize (RArgsCons a as) = 1 + freshRArgSize a + freshRArgsSize as

freshRArgSize :: FreshRArg x a -> Int
freshRArgSize (FRArgRANom c) = 1 + freshCoSize c
freshRArgSize (FRArgRARep r) = 1 + freshRCoSize r
freshRArgSize (FRArgRAPhant t1 t2) = 1 + freshTySize t1 + freshTySize t2

freshESize :: FreshE x e -> Int
freshESize FEEMatch = 1
freshESize (FEVar n) = 1 + neqSize n
freshESize (FEELam a b) = 1 + freshTySize a + freshESize b
freshESize (FEELamR a b) = 1 + freshTySize a + freshESize b
freshESize (FEEApp f e) = 1 + freshESize f + freshESize e
freshESize (FEETLam k b) = 1 + freshKSize k + freshESize b
freshESize (FEETApp e t) = 1 + freshESize e + freshTySize t
freshESize (FEECoLam a b e) = 1 + freshTySize a + freshTySize b + freshESize e
freshESize (FEECoLamR a b e) = 1 + freshTySize a + freshTySize b + freshESize e
freshESize (FEEPack schema w e) = 1 + freshTySize schema + freshTySize w + freshESize e
freshESize (FEEUnpack t p r b) = 1 + freshTySize t + freshESize p + freshTySize r + freshESize b
freshESize (FEEObservedField t p q) = 1 + freshTySize t + freshESize p + freshESize q
freshESize (FEEObservedCase t p q r arms) = 1 + freshTySize t + freshESize p + freshESize q + freshTySize r + freshEsSize arms
freshESize (FEEPrivateField t p q) = 1 + freshTySize t + freshESize p + freshESize q
freshESize (FEEUnpackNested t p r arms) = 1 + freshTySize t + freshESize p + freshTySize r + freshEsSize arms
freshESize (FEEUnpackCase t p r arms) = 1 + freshTySize t + freshESize p + freshTySize r + freshEsSize arms
freshESize (FEEUnpackPack schema w e body) = 1 + freshTySize schema + freshTySize w + freshESize e + freshESize body
freshESize (FEECoApp f c) = 1 + freshESize f + freshCoSize c
freshESize (FEECoAppR f c) = 1 + freshESize f + freshRCoSize c
freshESize (FEECast e c) = 1 + freshESize e + freshCoSize c
freshESize (FEECastR e r) = 1 + freshESize e + freshRCoSize r
freshESize (FEECon ts xs kos es) = 1 + freshTysSize ts + freshTysSize xs + freshRArgsSize kos + freshEsSize es
freshESize (FEECaseMatch e r m u) = 1 + freshESize e + freshTySize r + freshESize m + freshESize u
freshESize (FEECaseLit e r as def) = 1 + freshESize e + freshTySize r + freshEsSize as + freshESize def
freshESize (FEECase e r alts) = 1 + freshESize e + freshTySize r + freshEsSize alts
freshESize (FEECaseR i e c r alts) = 1 + freshTySize i + freshESize e + freshCoSize c + freshTySize r + freshEsSize alts
freshESize (FEELet a e b) = 1 + freshTySize a + freshESize e + freshESize b
freshESize (FEEFix a e) = 1 + freshTySize a + freshESize e
freshESize FEELit = 1
freshESize (FEETy t) = 1 + freshTySize t
freshESize (FEEAbsurd t c) = 1 + freshTySize t + freshCoSize c

freshEsSize :: FreshEs x es -> Int
freshEsSize EsNil = 1
freshEsSize (EsCons e es) = 1 + freshESize e + freshEsSize es

lookupSize :: Lookup xs i x -> Int
lookupSize LHere = 1
lookupSize (LThere l) = 1 + lookupSize l

entrySize :: LookupEntry g x e -> Int
entrySize EHere = 1
entrySize (EThere l) = 1 + entrySize l

neqSize :: Neq x y -> Int
neqSize (NeqLt p) = 1 + leSize p
neqSize (NeqGt p) = 1 + leSize p

leSize :: LE x y -> Int
leSize LEZero = 1
leSize (LESucc p) = 1 + leSize p

-- | Force a function endpoint view.
funViewSize :: FunView t a b -> Int
funViewSize OrdinaryFun = 1
funViewSize RetainedFun = 1

-- | Force a nominal visibility agreement.
sameRetVisSize :: SameRetVis vl vr -> Int
sameRetVisSize BothRequired = 1
sameRetVisSize BothDictionary = 1
sameRetVisSize BothSpecified = 1
sameRetVisSize BothInferred = 1
sameRetVisSize SpecifiedInferred = 1
sameRetVisSize InferredSpecified = 1

-- | Force the kind and scope evidence of every declared family equation.
wfRulesSize :: WfFamilyRules sig ks rules -> Int
wfRulesSize WfRulesNil = 1
wfRulesSize (WfRulesCons wk Refl lhs rhs sc rs) = 1 + wfKindsSize wk + kargsSize lhs + kindSize rhs + scopedTySize sc + wfRulesSize rs

-- | Force the match and all earlier rigid mismatches of the requested equation.
selectSize :: SelectedAt rs i us rhs env -> Int
selectSize (AtFirst m) = 1 + matchesSize m
selectSize (AtLater m rest) = 1 + missesSize m + selectSize rest

matchesSize :: MatchesU ps args suf env -> Int
matchesSize MatchNil = 1
matchesSize (MatchCons (Is _) m ms) = 1 + matchSize m + matchesSize ms
matchSize :: MatchU p u suf env -> Int
matchSize MatchCapture = 1
matchSize (MatchCon (Is _) Refl ms) = 1 + matchesSize ms
missesSize :: MissesU ps args -> Int
missesSize (MissHere m) = 1 + missSize m
missesSize (MissThere ms) = 1 + missesSize ms
missSize :: MissU p u -> Int
missSize (MissHead (Is _) Refl neq) = 1 + neqSize neq
missSize (MissBelow (Is _) Refl m) = 1 + missesSize m

-- | Force each step of the recorded package computation.
traceSize :: StepsTo sig g p q -> Int
traceSize StarRefl = 1
traceSize (StarStep s rest) = 1 + stepSize s + traceSize rest

-- | Force the concrete package value used by a replay.
observationSize :: PackedWitness sig g p schema w -> Int
observationSize (BareWitness v) = valueSize v
observationSize (CastWitness v tags) = valueSize v + sameKindTagSize tags
