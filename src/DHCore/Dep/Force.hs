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
    kcoSize (..),
    subMultSize (..),
    kindSize (..),
    runtimeTypeSize (..),
    rolesOkSize (..),
) where

import DHCore.Dep.AlmostDevoid (DevoidCo (..), DevoidCos (..), DevoidKCo (..), DevoidRArg (..), DevoidRArgs (..), DevoidRCo (..))
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Desc (freshTm4Size, freshTms4Size)
import DHCore.Dep.Desc.Mask (maskedTmSize)
import DHCore.Dep.Family.Match
import DHCore.Dep.Family.Select (SelectedAt (..))
import DHCore.Dep.Fresh (FreshCo (..), FreshK (..), FreshRArg (..), FreshRArgs (..), FreshRCo (..), FreshSizeOrd (..), FreshSizeSub (..), FreshSubMultCo (..), FreshTy (..), FreshTys (..), LetIndexOk (..), Neq (..), TypeUnusedE (..), TypeUnusedEs (..))
import DHCore.Dep.Scoped (scopedKSize, scopedTySize)
import DHCore.Dep.Sig (AlgDecl (..), FieldsOf (..), LookupAlg (..), MultProd (..))
import DHCore.Dep.Step (CastRValue (..), DelayValue (..), LamValue (..), PackedWitness (..), PrimFieldReduction (..), SameKindTag (..), Step (..), StepsTo, Value (..))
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
derivSize TyMultOne = 1
derivSize TyMultMany = 1
derivSize (TyMultMul dp dq) = 1 + derivSize dp + derivSize dq
derivSize TySize0 = 1
derivSize (TySizeUp di) = 1 + derivSize di
derivSize (TySizeMax di dj) = 1 + derivSize di + derivSize dj
derivSize (TySizeFin di) = 1 + derivSize di
derivSize TySizeInfty = 1
derivSize (TyVar l) = 1 + entrySize l
derivSize (TyVarR l) = 1 + entrySize l
derivSize (TyVarTR l) = 1 + entrySize l
derivSize (TyLam kmp ka db fr) = 1 + kindSize kmp + kindSize ka + derivSize db + freshTySize fr
derivSize (TyLamR kmp ka kb db) = 1 + kindSize kmp + kindSize ka + kindSize kb + derivSize db
derivSize (TyApp df de) = 1 + derivSize df + derivSize de
derivSize (TyAppR df de) = 1 + derivSize df + derivSize de
derivSize (TyTLam wk kb db) = 1 + wfKindSize wk + kindSize kb + derivSize db
derivSize TyLit = 1
derivSize (TyTApp de kt) = 1 + derivSize de + kindSize kt
derivSize (TyCoLam k1 k2 kb db) = 1 + kindSize k1 + kindSize k2 + kindSize kb + derivSize db
derivSize (TyCoLamR k1 k2 kb db) = 1 + kindSize k1 + kindSize k2 + kindSize kb + derivSize db
derivSize (TyPack ks kw de) = 1 + kindSize ks + kindSize kw + derivSize de
derivSize (TyUnpack kmp trk k p b) = kindSize kmp + trkSize trk + 1 + kindSize k + derivSize p + derivSize b
derivSize (TyPrivateField trk k orig cur tr) = trkSize trk + 1 + kindSize k + derivSize orig + derivSize cur + traceSize tr
derivSize (TyObservedCase _ _ k p q tr l ka kr arms) = 1 + kindSize k + derivSize p + derivSize q + traceSize tr + lookupAlgSize l + kargsSize ka + runtimeTypeSize kr + altsOkSize arms
derivSize (TyObservedField obs q z tr) = 1 + observationSize obs + derivSize q + derivSize z + traceSize tr
derivSize (TyUnpackNested _ _ k p l ka kr arms) = 1 + kindSize k + derivSize p + lookupAlgSize l + kargsSize ka + runtimeTypeSize kr + altsOkSize arms
derivSize (TyUnpackCase _ _ k p l ka kr arms) = 1 + kindSize k + derivSize p + lookupAlgSize l + kargsSize ka + runtimeTypeSize kr + altsOkSize arms
derivSize (TyUnpackPack kmp _ dp db) = 1 + kindSize kmp + derivSize dp + derivSize db
derivSize (TyCoApp df dco) = 1 + derivSize df + coSize dco
derivSize (TyCoAppR df dco) = 1 + derivSize df + rcoSize dco
derivSize (TyCastSolo de d kf) = 1 + derivSize de + coSize d + kindSize kf
derivSize (TyCastRSolo de d kf) = 1 + derivSize de + rcoSize d + kindSize kf
derivSize (TyCastPrim de d) = 1 + derivSize de + coSize d
derivSize (TyCast de dco kt) = 1 + derivSize de + coSize dco + kindSize kt
derivSize (TyCastRPrim de d) = 1 + derivSize de + rcoSize d
derivSize (TyCastR de drco kt) = 1 + derivSize de + rcoSize drco + kindSize kt
derivSize (TySubMult de dsc) = 1 + derivSize de + subMultSize dsc
derivSize (TyCon ld lc ka ok) = 1 + lookupAlgSize ld + lookupSize lc + kargsSize ka + slotsOkSize ok
derivSize (TyCaseMatch de kr dm du) = 1 + derivSize de + runtimeTypeSize kr + derivSize dm + derivSize du
derivSize (TySolo kf de) = 1 + kindSize kf + derivSize de
derivSize (TyCaseSolo mult de da kr) = mult `seq` 1 + derivSize de + derivSize da + kindSize kr
derivSize (TyIntAdd a b) = 1 + derivSize a + derivSize b
derivSize (TyCaseLit de result Refl ds df) = 1 + derivSize de + runtimeTypeSize result + litBranchesSize ds + derivSize df
derivSize (TyCase kq de ld ka kr ok) = 1 + kindSize kq + derivSize de + lookupAlgSize ld + kargsSize ka + runtimeTypeSize kr + altsOkSize ok
derivSize (TyCaseR kq de ki dco ld ka kr ok) =
    1 + kindSize kq + derivSize de + kindSize ki + coSize dco + lookupAlgSize ld + kargsSize ka + kindSize kr + altsROkSize ok
derivSize (TyLet kmp ka de db fr li) = 1 + kindSize kmp + kindSize ka + derivSize de + derivSize db + freshTySize fr + letIndexSize li
derivSize (TyFix ka de) = 1 + kindSize ka + derivSize de
derivSize (TyAbsurd dco ap kr) = 1 + coSize dco + apartSize ap + kindSize kr
derivSize (TySizeOrdLam isp kp _ kr de) = 1 + isSizeOrdPredSize isp + kindSize kp + kindSize kr + derivSize de
derivSize (TySizeSubLam ka kb _ kr de) = 1 + kindSize ka + kindSize kb + kindSize kr + derivSize de
derivSize (TySizeOrdApp df dev) = 1 + derivSize df + sizeOrdSize dev
derivSize (TySizeSubApp df dsc) = 1 + derivSize df + sizeSubSize dsc
derivSize (TyDelay ki kf dbody) = 1 + kindSize ki + kindSize kf + derivSize dbody
derivSize (TyForce dd kj dev) = 1 + derivSize dd + kindSize kj + sizeOrdSize dev
derivSize (TyCoerceSize de dsc) = 1 + derivSize de + sizeSubSize dsc

-- | Force a signature well-formedness derivation.
wfSigSize :: WfSig sig -> Int
wfSigSize = wfDeclsSize

wfDeclsSize :: WfDecls sig ds -> Int
wfDeclsSize WfDeclsNil = 1
wfDeclsSize (WfDeclsCons wks cs ds) = 1 + wfKindsSize wks + wfConsSize cs + wfDeclsSize ds
wfDeclsSize (WfDeclsCoCons wks cs ds) = 1 + wfKindsSize wks + wfConsSize cs + wfDeclsSize ds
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
wfSlotsSize (WfSlotsSizeOrd kl kr fl fr rest) = 1 + kindSize kl + kindSize kr + scopedTySize fl + scopedTySize fr + wfSlotsSize rest
wfSlotsSize (WfSlotsField kmp scmp kf sc rest) = 1 + kindSize kmp + scopedTySize scmp + kindSize kf + scopedTySize sc + wfSlotsSize rest

-- | Force a kinding derivation.
runtimeTypeSize :: RuntimeType sig g r -> Int
runtimeTypeSize (LiftedResult kr) = 1 + kindSize kr
runtimeTypeSize (SoloResult kf) = 1 + kindSize kf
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
kindSize KMultiplicity = 1
kindSize KMultOne = 1
kindSize KMultMany = 1
kindSize (KMultMul kp kq) = 1 + kindSize kp + kindSize kq
kindSize KSize = 1
kindSize KExtSize = 1
kindSize KSize0 = 1
kindSize (KSizeUp ki) = 1 + kindSize ki
kindSize (KSizeMax ki kj) = 1 + kindSize ki + kindSize kj
kindSize (KSizeFin ki) = 1 + kindSize ki
kindSize KSizeInfty = 1
kindSize (KSizeLt ki kj) = 1 + kindSize ki + kindSize kj
kindSize (KSizeLe ki kj) = 1 + kindSize ki + kindSize kj
kindSize (KSizeSub ka kb) = 1 + kindSize ka + kindSize kb
kindSize (KDelayed ki kf) = 1 + kindSize ki + kindSize kf
kindSize (KSizeArr kp kb) = 1 + kindSize kp + kindSize kb
kindSize (KArr km kmp a b) = 1 + kindSize km + kindSize kmp + kindSize a + kindSize b
kindSize (KAll km wk b) = 1 + kindSize km + wfKindSize wk + kindSize b
kindSize (KExists wk b) = 1 + wfKindSize wk + kindSize b
kindSize (KPi Refl kmp a b) = 1 + kindSize kmp + kindSize a + kindSize b
kindSize (KCoArr k1 k2 b) = 1 + kindSize k1 + kindSize k2 + kindSize b
kindSize (KCoArrR k1 k2 b) = 1 + kindSize k1 + kindSize k2 + kindSize b
kindSize (KHidden trk p) = trkSize trk + 1 + derivSize p
kindSize (KFamily l ka) = 1 + lookupSize l + kargsSize ka
kindSize (KCon l) = 1 + lookupSize l
kindSize KPrim = 1
kindSize (KSolo ka) = 1 + kindSize ka
kindSize (KArrSolo km kmp ka kb) = 1 + kindSize km + kindSize kmp + kindSize ka + kindSize kb
kindSize (KArrPrim km kmp ka) = 1 + kindSize km + kindSize kmp + kindSize ka
kindSize (KApp hf ha trk) = 1 + kindSize hf + kindSize ha + trkSize trk
kindSize (KCApp hf dco trk) = 1 + kindSize hf + coSize dco + trkSize trk
kindSize (KCast shk ht hk) = 1 + sameHigherKindSize shk + kindSize ht + kcoSize hk
kindSize (KPro ld ka lc fo kf) = 1 + lookupAlgSize ld + kargsSize ka + lookupSize lc + fieldsOfSize fo + kfieldsSize kf
kindSize (KTm de Refl) = 1 + derivSize de

trkSize :: TypeRetKind k -> Int
trkSize TRKType = 1
trkSize TRKFun = 1
trkSize TRKCoFun = 1

higherKindSize :: HigherKind k -> Int
higherKindSize HKFun = 1
higherKindSize HKCoFun = 1

sameHigherKindSize :: SameHigherKind k1 k2 -> Int
sameHigherKindSize SHKFun = 1
sameHigherKindSize SHKCoFun = 1

kargsSize :: KArgs sig g ts ks env -> Int
kargsSize KArgsNil = 1
kargsSize (KArgsCons k ks) = 1 + kindSize k + kargsSize ks

kfieldsSize :: KFields sig g ts fs env -> Int
kfieldsSize KFieldsNil = 1
kfieldsSize (KFieldsCons k ks) = 1 + kindSize k + kfieldsSize ks

-- | Force a kind coercion derivation.
kcoSize :: KCoHas sig g kco k1 k2 -> Int
kcoSize (KCRefl w) = 1 + wfKindSize w
kcoSize (KCSym d) = 1 + kcoSize d
kcoSize (KCTrans d1 d2) = 1 + kcoSize d1 + kcoSize d2
kcoSize (KCTy wk1 wk2 d) = 1 + wfKindSize wk1 + wfKindSize wk2 + coSize d
kcoSize (KCFun skt dm km1 km2 d1 wk1 wk2 wkb1 wkb2 trk1 trk2 d2) =
    1 + sameKindTagSize skt + coSize dm + kindSize km1 + kindSize km2 + kcoSize d1 + wfKindSize wk1 + wfKindSize wk2 + wfKindSize wkb1 + wfKindSize wkb2 + trkSize trk1 + trkSize trk2 + kcoSize d2
kcoSize (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 trk1 trk2 d1 d2 dk ad) =
    1 + kindSize kt1 + kindSize ks1 + kindSize kt2 + kindSize ks2 + wfKindSize wkb1 + wfKindSize wkb2 + trkSize trk1 + trkSize trk2 + coSize d1 + coSize d2 + kcoSize dk + devoidKCoSize ad
kcoSize (KCAllDom dr) = 1 + rcoSize dr

-- | Force a nominal coercion derivation.
coSize :: CoHas sig g co t1 t2 -> Int
coSize (CRefl h) = 1 + kindSize h
coSize (CSym d) = 1 + coSize d
coSize (CTrans d1 d2) = 1 + coSize d1 + coSize d2
coSize (CVar l) = 1 + entrySize l
coSize (CFamily l li ka chosen) = 1 + lookupSize l + lookupSize li + kargsSize ka + selectSize chosen
coSize (CFamilyCong l ds ka kb) = 1 + lookupSize l + coArgsSize ds + kargsSize ka + kargsSize kb
coSize (CCon args k1 k2) = 1 + coArgsSize args + kindSize k1 + kindSize k2
coSize (CApp c1 c2 k1 k2) = 1 + coSize c1 + coSize c2 + kindSize k1 + kindSize k2
coSize (CCApp d0 k1 k2) = 1 + coSize d0 + kindSize k1 + kindSize k2
coSize (CAppL h1 h2 c) = 1 + matchHeadSize h1 + matchHeadSize h2 + coSize c
coSize (CAppR h1 h2 c) = 1 + matchHeadSize h1 + matchHeadSize h2 + coSize c
coSize (CPro args k1 k2) = 1 + coArgsSize args + kindSize k1 + kindSize k2
coSize (CStep st de dr) = 1 + stepSize st + derivSize de + derivSize dr
coSize (CNthCon d Refl Refl l1 l2) = 1 + coSize d + lookupSize l1 + lookupSize l2
coSize (CNthPro d l1 l2) = 1 + coSize d + lookupSize l1 + lookupSize l2
coSize (CCaseR i r s ks dl du) = 1 + coSize i + coSize r + coSize s + coArgsSize ks + derivSize dl + derivSize du
coSize (CCase r s ks dl du) = 1 + coSize r + coSize s + coArgsSize ks + derivSize dl + derivSize du
coSize (CCall args d1 d2) = 1 + coArgsSize args + derivSize d1 + derivSize d2
coSize (CMultMul d1 d2) = 1 + coSize d1 + coSize d2
coSize (CSelMult v1 v2 d) = 1 + funViewSize v1 + funViewSize v2 + coSize d
coSize (CSelMultR v1 v2 d) = 1 + funViewSize v1 + funViewSize v2 + rcoSize d
coSize (CArr km dp d1 d2) = 1 + kindSize km + coSize dp + coSize d1 + coSize d2
coSize (CAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) =
    1 + sameKindTagSize skt + coSize dm + kindSize km1 + kindSize km2 + kcoSize dk + wfKindSize wk1 + wfKindSize wk2 + kindSize kb1 + kindSize kb2 + coSize db
coSize (CAll km wk d) = 1 + kindSize km + wfKindSize wk + coSize d
coSize (CExists d h1 h2) = 1 + coSize d + kindSize h1 + kindSize h2
coSize (CPi v kmp ka k1 k2 d) = 1 + sameRetVisSize v + kindSize kmp + kindSize ka + kindSize k1 + kindSize k2 + coSize d
coSize (CPiD v dp kmp1 kmp2 d1 ka1 ka2 k1 k2 d2) = 1 + sameRetVisSize v + coSize dp + kindSize kmp1 + kindSize kmp2 + coSize d1 + kindSize ka1 + kindSize ka2 + kindSize k1 + kindSize k2 + coSize d2
coSize (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db ad) =
    1 + kindSize kt1 + kindSize ks1 + kindSize kt2 + kindSize ks2 + kindSize kb1 + kindSize kb2 + coSize d1 + coSize d2 + coSize db + devoidCoSize ad
coSize (CPiDom d) = 1 + coSize d
coSize (CDom v1 v2 d) = 1 + funViewSize v1 + funViewSize v2 + coSize d
coSize (CCod d) = 1 + coSize d
coSize (CInst d darg kt1 kt2) = 1 + coSize d + coSize darg + kindSize kt1 + kindSize kt2
coSize (CInstR d darg kt1 kt2) = 1 + coSize d + coSize darg + kindSize kt1 + kindSize kt2
coSize (CCoInst d d1 d2) = 1 + coSize d + coSize d1 + coSize d2
coSize (CGReflFun kt) = 1 + kindSize kt
coSize (CGRefl kt d kc) = 1 + kindSize kt + coSize d + kindSize kc
coSize (CFieldR dr Refl Refl ld lc Refl sa ok Refl Refl) =
    1 + rcoSize dr + lookupAlgSize ld + lookupSize lc + slotAtSize sa + slotsOkSize ok
coSize (CCoArrL dr) = 1 + rcoSize dr
coSize (CCoArrR dr) = 1 + rcoSize dr
coSize (CKindDom dk) = 1 + kcoSize dk
coSize (CLam kmp da ka1 ka2 db du1 fr1 du2 fr2) =
    1 + kindSize kmp + coSize da + kindSize ka1 + kindSize ka2 + coSize db + derivSize du1 + freshTySize fr1 + derivSize du2 + freshTySize fr2
coSize (CLamR v kmp da ka1 ka2 db kr1 du1 kr2 du2) =
    1 + sameRetVisSize v + kindSize kmp + coSize da + kindSize ka1 + kindSize ka2 + coSize db + kindSize kr1 + derivSize du1 + kindSize kr2 + derivSize du2
coSize (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2) =
    1 + sameKindTagSize skt + kcoSize dk + wfKindSize wk1 + wfKindSize wk2 + coSize db + kindSize kr1 + derivSize du1 + kindSize kr2 + derivSize du2
coSize (CCoLam kt1 ks1 kt2 ks2 d1 d2 db ad kr1 du1 kr2 du2) =
    1 + kindSize kt1 + kindSize ks1 + kindSize kt2 + kindSize ks2 + coSize d1 + coSize d2 + coSize db + devoidCoSize ad + kindSize kr1 + derivSize du1 + kindSize kr2 + derivSize du2
coSize (CFix da ka1 ka2 db du1 du2) =
    1 + coSize da + kindSize ka1 + kindSize ka2 + coSize db + derivSize du1 + derivSize du2
coSize (CLet kmp da ka1 ka2 de dv1 dv2 db du1 fr1 li1 du2 fr2 li2) =
    1 + kindSize kmp + coSize da + kindSize ka1 + kindSize ka2 + coSize de + derivSize dv1 + derivSize dv2 + coSize db + derivSize du1 + freshTySize fr1 + letIndexSize li1 + derivSize du2 + freshTySize fr2 + letIndexSize li2
coSize (CAbsurd dr kr1 kr2 d1 ap1 d2 ap2) =
    1 + coSize dr + kindSize kr1 + kindSize kr2 + coSize d1 + apartSize ap1 + coSize d2 + apartSize ap2
coSize (CSizeUp d) = 1 + coSize d
coSize (CSizeUpDom d) = 1 + coSize d
coSize (CSizeMax d1 d2) = 1 + coSize d1 + coSize d2
coSize (CSizeFin d) = 1 + coSize d
coSize (CSizeFinDom d) = 1 + coSize d
coSize (CSizeLt d1 d2) = 1 + coSize d1 + coSize d2
coSize (CSizeLe d1 d2) = 1 + coSize d1 + coSize d2
coSize (CSizeOrdLtL d) = 1 + coSize d
coSize (CSizeOrdLtR d) = 1 + coSize d
coSize (CSizeOrdLeL d) = 1 + coSize d
coSize (CSizeOrdLeR d) = 1 + coSize d
coSize (CSizeSub d1 d2) = 1 + coSize d1 + coSize d2
coSize (CSizeSubL d) = 1 + coSize d
coSize (CSizeSubR d) = 1 + coSize d
coSize (CDelayed d1 d2) = 1 + coSize d1 + coSize d2
coSize (CDelayedSize d) = 1 + rcoSize d
coSize (CDelayedFn d) = 1 + rcoSize d
coSize (CSizeArr d1 d2) = 1 + coSize d1 + coSize d2
coSize (CSizeArrDom d) = 1 + rcoSize d
coSize (CSizeArrCod d) = 1 + coSize d

coArgsSize :: CoArgs sig g kos ts1 ts2 -> Int
coArgsSize CoArgsNil = 1
coArgsSize (CoArgsCons c cs) = 1 + coSize c + coArgsSize cs

-- | Force a representational coercion derivation.
rcoSize :: RCoHas sig g rco t1 t2 -> Int
rcoSize (RCReplay trk seen p q kw tr) = trkSize trk + 1 + observationSize seen + derivSize p + derivSize q + kindSize kw + traceSize tr
rcoSize (RCPackKind v dp kt dc) = 1 + valueSize v + derivSize dp + kindSize kt + rcoSize dc
rcoSize (RCPackField v dp kt dc) = 1 + valueSize v + derivSize dp + kindSize kt + rcoSize dc
rcoSize (RCRefl h) = 1 + kindSize h
rcoSize (RCVar l) = 1 + entrySize l
rcoSize (RCCoArrLR d) = 1 + rcoSize d
rcoSize (RCCoArrRR d) = 1 + rcoSize d
rcoSize (RCSym d) = 1 + rcoSize d
rcoSize (RCTrans d1 d2) = 1 + rcoSize d1 + rcoSize d2
rcoSize (RCSub d) = 1 + coSize d
rcoSize (RCNew l ka) = 1 + lookupSize l + kargsSize ka
rcoSize (RCArr km dp d1 d2) = 1 + kindSize km + coSize dp + rcoSize d1 + rcoSize d2
rcoSize (RCAll km wk d) = 1 + kindSize km + wfKindSize wk + rcoSize d
rcoSize (RCAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) =
    1 + sameKindTagSize skt + coSize dm + kindSize km1 + kindSize km2 + kcoSize dk + wfKindSize wk1 + wfKindSize wk2 + kindSize kb1 + kindSize kb2 + rcoSize db
rcoSize (RCExists d h1 h2) = 1 + rcoSize d + kindSize h1 + kindSize h2
rcoSize (RCPi origin kmp ka k1 k2 d) = origin `seq` (1) + kindSize kmp + kindSize ka + kindSize k1 + kindSize k2 + rcoSize d
rcoSize (RCPiD origin dp kmp1 kmp2 d1 ka1 ka2 k1 k2 d2) = origin `seq` (1) + coSize dp + kindSize kmp1 + kindSize kmp2 + coSize d1 + kindSize ka1 + kindSize ka2 + kindSize k1 + kindSize k2 + rcoSize d2
rcoSize (RCCon rs l args k1 k2) = 1 + rolesOkSize rs + lookupSize l + rcoArgsSize args + kindSize k1 + kindSize k2
rcoSize (RCApp r c k1 k2) = 1 + rcoSize r + coSize c + kindSize k1 + kindSize k2
rcoSize (RCFunDom v1 v2 d) = 1 + funViewSize v1 + funViewSize v2 + rcoSize d
rcoSize (RCFunInst v1 v2 d de) = 1 + funViewSize v1 + funViewSize v2 + rcoSize d + derivSize de
rcoSize (RCDom d) = 1 + rcoSize d
rcoSize (RCSoloField ka kb d) = 1 + kindSize ka + kindSize kb + rcoSize d
rcoSize (RCCod d) = 1 + rcoSize d
rcoSize (RCInst d kt) = 1 + rcoSize d + kindSize kt
rcoSize (RCInstK d kt) = 1 + rcoSize d + kindSize kt
rcoSize (RCInstArr shk d kt) = 1 + sameHigherKindSize shk + rcoSize d + kindSize kt
rcoSize (RCPiDom d) = 1 + rcoSize d
rcoSize (RCInstR d de) = 1 + rcoSize d + derivSize de
rcoSize (RCCoInst d dco) = 1 + rcoSize d + coSize dco
rcoSize (RCCoInstR d dco) = 1 + rcoSize d + rcoSize dco
rcoSize (RCField dr Refl Refl ld lc Refl sa ok Refl Refl) =
    1 + rcoSize dr + lookupAlgSize ld + lookupSize lc + slotAtSize sa + slotsOkSize ok
rcoSize (RCSizeArr c1 r2) = 1 + coSize c1 + rcoSize r2
rcoSize (RCSizeArrCod r) = 1 + rcoSize r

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
slotsOkSize (SlotsSizeOrd d rest) = 1 + sizeOrdSize d + slotsOkSize rest

isSizeOrdPredSize :: IsSizeOrdPred p -> Int
isSizeOrdPredSize ISOPLt = 1
isSizeOrdPredSize ISOPLe = 1

sizeOrdSize :: SizeOrdHas sig g ev p -> Int
sizeOrdSize (SO_Var l) = 1 + entrySize l
sizeOrdSize (SO_CastLt d c1 c2 k1 k2) = 1 + sizeOrdSize d + coSize c1 + coSize c2 + kindSize k1 + kindSize k2
sizeOrdSize (SO_CastLe d c1 c2 k1 k2) = 1 + sizeOrdSize d + coSize c1 + coSize c2 + kindSize k1 + kindSize k2
sizeOrdSize (SO_ReflLe k) = 1 + kindSize k
sizeOrdSize (SO_ZeroLe k) = 1 + kindSize k
sizeOrdSize (SO_UpLt k) = 1 + kindSize k
sizeOrdSize (SO_TransLe d1 d2) = 1 + sizeOrdSize d1 + sizeOrdSize d2
sizeOrdSize (SO_TransLt d1 d2) = 1 + sizeOrdSize d1 + sizeOrdSize d2
sizeOrdSize (SO_TransLtLe d1 d2) = 1 + sizeOrdSize d1 + sizeOrdSize d2
sizeOrdSize (SO_TransLeLt d1 d2) = 1 + sizeOrdSize d1 + sizeOrdSize d2
sizeOrdSize (SO_LtToLe d) = 1 + sizeOrdSize d
sizeOrdSize (SO_UpMonoLe d) = 1 + sizeOrdSize d
sizeOrdSize (SO_UpMonoLt d) = 1 + sizeOrdSize d
sizeOrdSize (SO_LtUp d) = 1 + sizeOrdSize d
sizeOrdSize (SO_UpLe d) = 1 + sizeOrdSize d
sizeOrdSize (SO_MaxL k1 k2) = 1 + kindSize k1 + kindSize k2
sizeOrdSize (SO_MaxR k1 k2) = 1 + kindSize k1 + kindSize k2
sizeOrdSize (SO_MaxLubLe d1 d2) = 1 + sizeOrdSize d1 + sizeOrdSize d2
sizeOrdSize (SO_MaxLubLt d1 d2) = 1 + sizeOrdSize d1 + sizeOrdSize d2
sizeOrdSize (SO_FinInf k) = 1 + kindSize k
sizeOrdSize (SO_LeInf k) = 1 + kindSize k
sizeOrdSize (SO_ExtZeroLe k) = 1 + kindSize k
sizeOrdSize (SO_FinMonoLe d) = 1 + sizeOrdSize d
sizeOrdSize (SO_FinUnpackLe d) = 1 + sizeOrdSize d
sizeOrdSize (SO_FinLt d) = 1 + sizeOrdSize d
sizeOrdSize (SO_FinUnpackLt d) = 1 + sizeOrdSize d
sizeOrdSize (SO_ExtLtToLe d) = 1 + sizeOrdSize d
sizeOrdSize (SO_ExtUpLe d) = 1 + sizeOrdSize d
sizeOrdSize (SO_ExtLtToUpLe d) = 1 + sizeOrdSize d
sizeOrdSize (SO_ExtMaxLubLe d1 d2) = 1 + sizeOrdSize d1 + sizeOrdSize d2

sizeSubSize :: SizeSubHas sig g sc a b -> Int
sizeSubSize (SSubVarEv l) = 1 + entrySize l
sizeSubSize (SSubCast d c ka1 ka2 kb2) = 1 + sizeSubSize d + coSize c + kindSize ka1 + kindSize ka2 + kindSize kb2
sizeSubSize (SSubRefl ka) = 1 + kindSize ka
sizeSubSize (SSubTrans d1 d2) = 1 + sizeSubSize d1 + sizeSubSize d2
sizeSubSize (SSubFun km kmp ka1 ka2 kb1 kb2 d1 d2) = 1 + kindSize km + kindSize kmp + kindSize ka1 + kindSize ka2 + kindSize kb1 + kindSize kb2 + sizeSubSize d1 + sizeSubSize d2
sizeSubSize (SSubDelay ki kk kf kh dle dpw) = 1 + kindSize ki + kindSize kk + kindSize kf + kindSize kh + sizeOrdSize dle + sizeSubSize dpw

-- | Force a directed sub-multiplicity coercion derivation.
subMultSize :: SubMultHas sig g sc t1 t2 -> Int
subMultSize SMRefl = 1
subMultSize (SMOne km kw ka rb) = 1 + kindSize km + kindSize kw + kindSize ka + runtimeTypeSize rb
subMultSize (SMArr km kmp ka1 ka2 rb1 rb2 d1 d2) = 1 + kindSize km + kindSize kmp + kindSize ka1 + kindSize ka2 + runtimeTypeSize rb1 + runtimeTypeSize rb2 + subMultSize d1 + subMultSize d2
subMultSize (SMAll km wk kb1 kb2 d) = 1 + kindSize km + wfKindSize wk + kindSize kb1 + kindSize kb2 + subMultSize d
subMultSize (SMPi Refl Refl kmp ka kb1 kb2 d) = 1 + kindSize kmp + kindSize ka + kindSize kb1 + kindSize kb2 + subMultSize d
subMultSize (SMTrans d1 d2) = 1 + subMultSize d1 + subMultSize d2

multProdSize :: MultProd p q r -> Int
multProdSize MPOneL = 1
multProdSize MPOneR = 1
multProdSize MPManyL = 1
multProdSize MPManyR = 1
multProdSize MPMul = 1

slotMultsSize :: SlotMultsOk q slots env pis -> Int
slotMultsSize SlotMultsNil = 1
slotMultsSize (SlotMultsEx rest) = 1 + slotMultsSize rest
slotMultsSize (SlotMultsEq rest) = 1 + slotMultsSize rest
slotMultsSize (SlotMultsEqR rest) = 1 + slotMultsSize rest
slotMultsSize (SlotMultsPrim rest) = 1 + slotMultsSize rest
slotMultsSize (SlotMultsSizeOrd rest) = 1 + slotMultsSize rest
slotMultsSize (SlotMultsField mp rest) = 1 + multProdSize mp + slotMultsSize rest

fieldMultsSize :: FieldMultsOk q mpis env pis -> Int
fieldMultsSize FieldMultsNil = 1
fieldMultsSize (FieldMultsCons mp rest) = 1 + multProdSize mp + fieldMultsSize rest

altsOkSize :: AltsOk sig g q alts cs ts r -> Int
altsOkSize AltsNil = 1
altsOkSize (AltsCons sm d rest) = 1 + slotMultsSize sm + derivSize d + altsOkSize rest

altsROkSize :: AltsROk sig g q alts cs ts i d j r -> Int
altsROkSize AltsRNil = 1
altsROkSize (AltsRCons fo fm d rest) = 1 + fieldsOfSize fo + fieldMultsSize fm + derivSize d + altsROkSize rest

wfKindSize :: WfKind sig g k -> Int
wfKindSize WfKType = 1
wfKindSize WfKPrimIndex = 1
wfKindSize (WfKTy ka) = 1 + kindSize ka
wfKindSize (WfKFun km w1 w2 trk) = 1 + kindSize km + wfKindSize w1 + wfKindSize w2 + trkSize trk
wfKindSize (WfKCoFun k1 k2 w2 trk) = 1 + kindSize k1 + kindSize k2 + wfKindSize w2 + trkSize trk

rolesOkSize :: RolesOk sig rt ds rts -> Int
rolesOkSize RolesNil = 1
rolesOkSize (RolesDecl rks rc rest) = 1 + roleKindsSize rks + roleConsSize rc + rolesOkSize rest
rolesOkSize (RolesCoDecl rks rc rest) = 1 + roleKindsSize rks + roleConsSize rc + rolesOkSize rest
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
roleSlotsSize (RSSizeOrd r1 r2 rest) = 1 + roleTySize r1 + roleTySize r2 + roleSlotsSize rest
roleSlotsSize (RSField rmp rf rest) = 1 + roleTySize rmp + roleTySize rf + roleSlotsSize rest

roleKindSize :: RoleKind rt rs k -> Int
roleKindSize RKType = 1
roleKindSize RKUnboxed = 1
roleKindSize (RKTy ra) = 1 + roleTySize ra
roleKindSize (RKFun km r1 r2) = 1 + roleTySize km + roleKindSize r1 + roleKindSize r2
roleKindSize (RKCoFun r1 r2 rk) = 1 + roleTySize r1 + roleTySize r2 + roleKindSize rk

roleTySize :: RoleTy rt rs t req -> Int
roleTySize RTPhant = 1
roleTySize RTMatchability = 1
roleTySize RTMultiplicity = 1
roleTySize RTMultOne = 1
roleTySize RTMultMany = 1
roleTySize (RTMultMul p q) = 1 + roleTySize p + roleTySize q
roleTySize RTSize = 1
roleTySize RTExtSize = 1
roleTySize RTSize0 = 1
roleTySize (RTSizeUp i) = 1 + roleTySize i
roleTySize (RTSizeMax i j) = 1 + roleTySize i + roleTySize j
roleTySize (RTSizeFin i) = 1 + roleTySize i
roleTySize RTSizeInfty = 1
roleTySize (RTSizeLt i j) = 1 + roleTySize i + roleTySize j
roleTySize (RTSizeLe i j) = 1 + roleTySize i + roleTySize j
roleTySize (RTSizeSub a b) = 1 + roleTySize a + roleTySize b
roleTySize (RTDelayed i f) = 1 + roleTySize i + roleTySize f
roleTySize (RTSizeArr p b) = 1 + roleTySize p + roleTySize b
roleTySize (RTVar l ge) = 1 + lookupSize l + roleGeSize ge
roleTySize (RTArr km kmp a b) = 1 + roleTySize km + roleTySize kmp + roleTySize a + roleTySize b
roleTySize (RTAll km rk b) = 1 + roleTySize km + roleKindSize rk + roleTySize b
roleTySize (RTExists rk b) = 1 + roleKindSize rk + roleTySize b
roleTySize (RTPi kmp a b) = 1 + roleTySize kmp + roleTySize a + roleTySize b
roleTySize (RTCoArr a b c) = 1 + roleTySize a + roleTySize b + roleTySize c
roleTySize (RTCoArrR a b c) = 1 + roleTySize a + roleTySize b + roleTySize c
roleTySize RTCon = 1
roleTySize (RTSolo ra) = 1 + roleTySize ra
roleTySize RTPrim = 1
roleTySize (RTApp rf ra) = 1 + roleTySize rf + roleTySize ra
roleTySize (RTCApp rf) = 1 + roleTySize rf
roleTySize (RTDApp l args) = 1 + lookupSize l + roleArgsSize args
roleTySize (RTCast rt0) = 1 + roleTySize rt0
roleTySize (RTFamily rs) = 1 + roleTysSize rs
roleTySize (RTPro ts fs) = 1 + roleTysSize ts + roleTysSize fs
roleTySize (RTHidden p) = 1 + roleExprSize p
roleTySize (RTTm re) = 1 + roleExprSize re

roleExprSize :: RoleExpr rt rs e -> Int
roleExprSize REMatch = 1
roleExprSize REMultOne = 1
roleExprSize REMultMany = 1
roleExprSize (REMultMul p q) = 1 + roleExprSize p + roleExprSize q
roleExprSize RESize0 = 1
roleExprSize (RESizeUp i) = 1 + roleExprSize i
roleExprSize (RESizeMax i j) = 1 + roleExprSize i + roleExprSize j
roleExprSize (RESizeFin i) = 1 + roleExprSize i
roleExprSize RESizeInfty = 1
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
roleExprSize (RESubMult e) = 1 + roleExprSize e
roleExprSize (RECon xs es) = 1 + roleTysSize xs + roleExprsSize es
roleExprSize (RECaseMatch re rm ru) = 1 + roleExprSize re + roleExprSize rm + roleExprSize ru
roleExprSize (RESolo re) = 1 + roleExprSize re
roleExprSize (RECaseSolo d da) = 1 + roleExprSize d + roleExprSize da
roleExprSize (REIntAdd a b) = 1 + roleExprSize a + roleExprSize b
roleExprSize (RECaseLit de ds df) = 1 + roleExprSize de + roleExprsSize ds + roleExprSize df
roleExprSize (RECase e alts) = 1 + roleExprSize e + roleExprsSize alts
roleExprSize (RECaseR e alts) = 1 + roleExprSize e + roleExprsSize alts
roleExprSize (RELet a b) = 1 + roleExprSize a + roleExprSize b
roleExprSize (REFix e) = 1 + roleExprSize e
roleExprSize (RETy t) = 1 + roleTySize t
roleExprSize REAbsurd = 1
roleExprSize RELit = 1
roleExprSize (RESizeOrdLam b) = 1 + roleExprSize b
roleExprSize (RESizeSubLam b) = 1 + roleExprSize b
roleExprSize (RESizeOrdApp f) = 1 + roleExprSize f
roleExprSize (RESizeSubApp f) = 1 + roleExprSize f
roleExprSize (REDelay b) = 1 + roleExprSize b
roleExprSize (REForce j d) = 1 + roleTySize j + roleExprSize d
roleExprSize (RECoerceSize e) = 1 + roleExprSize e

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

-- | Size of the evidence for observing a primitive operand.
primFieldReductionSize :: PrimFieldReduction sig g e e' -> Int
primFieldReductionSize (FieldReduces st) = stepSize st
primFieldReductionSize (FieldDropsCast dr) = rcoSize dr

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
sameKindTagSize SKCoFun = 1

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
stepSize SCastMultOne = 1
stepSize SCastMultMany = 1
stepSize SCastMultMul = 1
stepSize SCastSize0 = 1
stepSize SCastSizeUp = 1
stepSize SCastSizeMax = 1
stepSize SCastSizeFin = 1
stepSize SCastSizeInfty = 1
stepSize SCastLit = 1
stepSize (SCastPack v) = 1 + valueSize v
stepSize (SCastSubMult Refl v) = 1 + valueSize v
stepSize SCastDelay = 1
stepSize (SCastCoerceSize Refl v) = 1 + valueSize v
stepSize (SCastCong Refl st) = 1 + stepSize st
stepSize (SCastLam lv) = 1 + lamValSize lv
stepSize (SCastCon ready dc Refl) = 1 + readySize ready + coSize dc
stepSize (SPush ld lc ready dc Refl) = 1 + lookupAlgSize ld + lookupSize lc + readySize ready + coSize dc
stepSize SCastTrans = 1
stepSize SCastNomR = 1
stepSize (SCastRCong Refl st) = 1 + stepSize st
stepSize SCastRNom = 1
stepSize SCastRTrans = 1
stepSize (SPushRCon ready dr Refl) = 1 + readySize ready + rcoSize dr
stepSize SPushRApp = 1
stepSize SPushRAppR = 1
stepSize (SPushRAppSM fsm v) = 1 + funSubMultSize fsm + valueSize v
stepSize (SPushRAppCS v) = 1 + valueSize v
stepSize (SPushRTApp dr) = 1 + rcoSize dr
stepSize (SPushRTAppK dr) = 1 + rcoSize dr
stepSize (SPushRTAppArr shk dr) = 1 + sameHigherKindSize shk + rcoSize dr
stepSize (SPushRTAppSM v dr) = 1 + valueSize v + rcoSize dr
stepSize (SPushRTAppKSM v dr) = 1 + valueSize v + rcoSize dr
stepSize (SPushRTAppArrSM v shk dr) = 1 + valueSize v + sameHigherKindSize shk + rcoSize dr
stepSize SSubMultRefl = 1
stepSize SSubMultTrans = 1
stepSize (SSubMultCong Refl st) = 1 + stepSize st
stepSize (SSubMultAppOne v) = 1 + valueSize v
stepSize (SSubMultAppArr v) = 1 + valueSize v
stepSize (SSubMultTApp v) = 1 + valueSize v
stepSize (SSubMultAppPi v) = 1 + valueSize v
stepSize SPushRCoApp = 1
stepSize SPushRCoAppR = 1
stepSize (SCaseMatchScrut st) = 1 + stepSize st
stepSize SCaseMatchM = 1
stepSize SCaseMatchU = 1
stepSize SCaseMatchCastM = 1
stepSize SCaseMatchCastU = 1
stepSize SCastSolo = 1
stepSize SCaseSolo = 1
stepSize (SCaseSoloScrut s) = 1 + stepSize s
stepSize (SCaseSoloCast d) = 1 + rcoSize d
stepSize (SIntAddLeft s) = 1 + primFieldReductionSize s
stepSize (SIntAddRight s) = 1 + primFieldReductionSize s
stepSize SIntAddValues = 1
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
stepSize SSizeOrdBeta = 1
stepSize SSizeSubBeta = 1
stepSize (SSizeOrdAppL st) = 1 + stepSize st
stepSize (SSizeSubAppL st) = 1 + stepSize st
stepSize (SForceCong st) = 1 + stepSize st
stepSize SForceBeta = 1
stepSize (SForceSubDelay v) = 1 + valueSize v
stepSize SCoerceSizeRefl = 1
stepSize SCoerceSizeTrans = 1
stepSize SCoerceSizeCast = 1
stepSize (SCoerceSizeCong Refl st) = 1 + stepSize st
stepSize (SCoerceSizeAppFun v) = 1 + valueSize v
stepSize (SPushRSizeOrdAppLt dr) = 1 + rcoSize dr
stepSize (SPushRSizeOrdAppLe dr) = 1 + rcoSize dr
stepSize (SPushRSizeSubApp dr) = 1 + rcoSize dr
stepSize (SPushRForce dv dr) = 1 + delayValSize dv + rcoSize dr

delayValSize :: DelayValue sig g e -> Int
delayValSize DVDelay = 1
delayValSize (DVCoerceDelay v) = 1 + valueSize v

lamValSize :: LamValue e -> Int
lamValSize LVLam = 1
lamValSize LVLamR = 1
lamValSize LVTLam = 1
lamValSize LVCoLam = 1
lamValSize LVCoLamR = 1
lamValSize LVSizeOrdLam = 1
lamValSize LVSizeSubLam = 1

funSubMultSize :: FunSubMult sc -> Int
funSubMultSize FSMOne = 1
funSubMultSize FSMArr = 1
funSubMultSize FSMPi = 1

-- | Force the value evidence carried by a package cast.
valueSize :: Value sig g e -> Int
valueSize VMatch = 1
valueSize VMultOne = 1
valueSize VMultMany = 1
valueSize VMultMul = 1
valueSize VSize0 = 1
valueSize VSizeUp = 1
valueSize VSizeMax = 1
valueSize VSizeFin = 1
valueSize VSizeInfty = 1
valueSize VLit = 1
valueSize VSolo = 1
valueSize VLam = 1
valueSize VLamR = 1
valueSize VTLam = 1
valueSize VCoLam = 1
valueSize VCoLamR = 1
valueSize VSizeOrdLam = 1
valueSize VSizeSubLam = 1
valueSize VDelay = 1
valueSize (VCoerceSize Refl v) = 1 + valueSize v
valueSize (VCon ready) = 1 + readySize ready
valueSize (VPack v) = 1 + valueSize v
valueSize (VSubMult Refl v) = 1 + valueSize v
valueSize (VCastR crv) = 1 + castRValSize crv

castRValSize :: CastRValue sig g v rco -> Int
castRValSize (CRVLam lv) = 1 + lamValSize lv
castRValSize CRVMatch = 1
castRValSize CRVMultOne = 1
castRValSize CRVMultMany = 1
castRValSize CRVMultMul = 1
castRValSize CRVSize0 = 1
castRValSize CRVSizeUp = 1
castRValSize CRVSizeMax = 1
castRValSize CRVSizeFin = 1
castRValSize CRVSizeInfty = 1
castRValSize CRVLit = 1
castRValSize CRVSolo = 1
castRValSize (CRVPack v) = 1 + valueSize v
castRValSize (CRVSubMult Refl v) = 1 + valueSize v
castRValSize CRVDelay = 1
castRValSize (CRVCoerceSize Refl v) = 1 + valueSize v
castRValSize (CRVNew ready neq dr Refl) = 1 + readySize ready + neqSize neq + rcoSize dr
castRValSize (CRVCast ready dr Refl) = 1 + readySize ready + rcoSize dr

slotAtSize :: SlotAt slots k f r -> Int
slotAtSize SAExKHere = 1
slotAtSize (SAExArrHere hk) = 1 + higherKindSize hk
slotAtSize (SAExTThere rest) = 1 + slotAtSize rest
slotAtSize (SAExUThere rest) = 1 + slotAtSize rest
slotAtSize (SAExKThere rest) = 1 + slotAtSize rest
slotAtSize (SAExArrThere hk rest) = 1 + higherKindSize hk + slotAtSize rest
slotAtSize SAEqL = 1
slotAtSize SAEqLRep = 1
slotAtSize SAEqR = 1
slotAtSize SAEqRRep = 1
slotAtSize (SAEqThere rest) = 1 + slotAtSize rest
slotAtSize (SAEqThereRep rest) = 1 + slotAtSize rest
slotAtSize SAFieldHere = 1
slotAtSize (SAFieldThere rest) = 1 + slotAtSize rest
slotAtSize (SAPrimThere rest) = 1 + slotAtSize rest
slotAtSize SASizeOrdL = 1
slotAtSize SASizeOrdR = 1
slotAtSize (SASizeOrdThere rest) = 1 + slotAtSize rest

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
tyHeadSize THMultiplicity = 1
tyHeadSize THMultOne = 1
tyHeadSize THMultMany = 1
tyHeadSize THMultMul = 1
tyHeadSize THSize = 1
tyHeadSize THExtSize = 1
tyHeadSize THSize0 = 1
tyHeadSize THSizeUp = 1
tyHeadSize THSizeFin = 1
tyHeadSize THSizeInfty = 1
tyHeadSize THSizeLtFin = 1
tyHeadSize THSizeLtExt = 1
tyHeadSize THSizeLeFin = 1
tyHeadSize THSizeLeExt = 1
tyHeadSize THSizeSub = 1
tyHeadSize THDelayedFin = 1
tyHeadSize THDelayedExt = 1
tyHeadSize THSizeArr = 1

apartSize :: Apart t1 t2 -> Int
apartSize (ApartLit Refl (Left Refl)) = 1
apartSize (ApartLit Refl (Right Refl)) = 1
apartSize (ApartMatch n) = 1 + neqSize n
apartSize (ApartArrMatch n) = 1 + neqSize n
apartSize (ApartArrMode n) = 1 + neqSize n
apartSize (ApartAllMode n) = 1 + neqSize n
apartSize (ApartPiMode n) = 1 + neqSize n
apartSize (ApartPro n) = 1 + neqSize n
apartSize (ApartCon n) = 1 + neqSize n
apartSize (ApartHead h1 h2 n) = 1 + tyHeadSize h1 + tyHeadSize h2 + neqSize n

fieldsOfSize :: FieldsOf slots mpis fs -> Int
fieldsOfSize FieldsOfNil = 1
fieldsOfSize (FieldsOfCons rest) = 1 + fieldsOfSize rest

freshTySize :: FreshTy x t -> Int
freshTySize (FreshTy _ p) = 1 + freshTm4Size p
freshTySize (FreshTyFlag _ _ Refl) = 1

freshKSize :: FreshK x k -> Int
freshKSize (FreshK _ p) = 1 + freshTm4Size p

freshTysSize :: FreshTys x ts -> Int
freshTysSize (FreshTys _ p) = 1 + freshTms4Size p

freshCoSize :: FreshCo x co -> Int
freshCoSize (FreshCo _ p) = 1 + freshTm4Size p

freshRCoSize :: FreshRCo x rco -> Int
freshRCoSize (FreshRCo _ p) = 1 + freshTm4Size p

freshRArgSize :: FreshRArg x arg -> Int
freshRArgSize (FreshRArg _ p) = 1 + freshTm4Size p

freshRArgsSize :: FreshRArgs x args -> Int
freshRArgsSize (FreshRArgs _ p) = 1 + freshTms4Size p

freshSubMultCoSize :: FreshSubMultCo x sc -> Int
freshSubMultCoSize (FreshSubMultCo _ p) = 1 + freshTm4Size p

freshSizeOrdSize :: FreshSizeOrd x ev -> Int
freshSizeOrdSize (FreshSizeOrd _ p) = 1 + freshTm4Size p

freshSizeSubSize :: FreshSizeSub x sc -> Int
freshSizeSubSize (FreshSizeSub _ p) = 1 + freshTm4Size p

typeUnusedESize :: TypeUnusedE x e -> Int
typeUnusedESize TUVar = 1
typeUnusedESize TUMatch = 1
typeUnusedESize TUMultOne = 1
typeUnusedESize TUMultMany = 1
typeUnusedESize (TUMultMul p q) = 1 + typeUnusedESize p + typeUnusedESize q
typeUnusedESize TUSize0 = 1
typeUnusedESize (TUSizeUp i) = 1 + typeUnusedESize i
typeUnusedESize (TUSolo i) = 1 + typeUnusedESize i
typeUnusedESize (TUSizeMax i j) = 1 + typeUnusedESize i + typeUnusedESize j
typeUnusedESize (TUSizeFin i) = 1 + typeUnusedESize i
typeUnusedESize TUSizeInfty = 1
typeUnusedESize TULit = 1
typeUnusedESize (TULam fm fa b) = 1 + freshTySize fm + freshTySize fa + typeUnusedESize b
typeUnusedESize (TULamR fm fa b) = 1 + freshTySize fm + freshTySize fa + typeUnusedESize b
typeUnusedESize (TUIntAdd a b) = 1 + typeUnusedESize a + typeUnusedESize b
typeUnusedESize (TUApp f a) = 1 + typeUnusedESize f + typeUnusedESize a
typeUnusedESize (TUCaseSolo f a) = 1 + typeUnusedESize f + typeUnusedESize a
typeUnusedESize (TUTLam fk b) = 1 + freshKSize fk + typeUnusedESize b
typeUnusedESize (TUTApp e ft) = 1 + typeUnusedESize e + freshTySize ft
typeUnusedESize (TUCoLam f1 f2 b) = 1 + freshTySize f1 + freshTySize f2 + typeUnusedESize b
typeUnusedESize (TUCoLamR f1 f2 b) = 1 + freshTySize f1 + freshTySize f2 + typeUnusedESize b
typeUnusedESize (TUCoApp f fc) = 1 + typeUnusedESize f + freshCoSize fc
typeUnusedESize (TUCoAppR f fr) = 1 + typeUnusedESize f + freshRCoSize fr
typeUnusedESize (TUPack fs fw e) = 1 + freshTySize fs + freshTySize fw + typeUnusedESize e
typeUnusedESize (TUUnpack fm fs p fr b) = 1 + freshTySize fm + freshTySize fs + typeUnusedESize p + freshTySize fr + typeUnusedESize b
typeUnusedESize (TUPrivateField fs o c) = 1 + freshTySize fs + typeUnusedESize o + typeUnusedESize c
typeUnusedESize (TUObservedCase fs o c fr as) = 1 + freshTySize fs + typeUnusedESize o + typeUnusedESize c + freshTySize fr + typeUnusedEsSize as
typeUnusedESize (TUObservedField fs c e) = 1 + freshTySize fs + typeUnusedESize c + typeUnusedESize e
typeUnusedESize (TUUnpackNested fs p fr as) = 1 + freshTySize fs + typeUnusedESize p + freshTySize fr + typeUnusedEsSize as
typeUnusedESize (TUUnpackCase fs p fr as) = 1 + freshTySize fs + typeUnusedESize p + freshTySize fr + typeUnusedEsSize as
typeUnusedESize (TUUnpackPack fm fs fw p b) = 1 + freshTySize fm + freshTySize fs + freshTySize fw + typeUnusedESize p + typeUnusedESize b
typeUnusedESize (TUCast e fc) = 1 + typeUnusedESize e + freshCoSize fc
typeUnusedESize (TUCastR e fr) = 1 + typeUnusedESize e + freshRCoSize fr
typeUnusedESize (TUSubMult e fs) = 1 + typeUnusedESize e + freshSubMultCoSize fs
typeUnusedESize (TUCon fts fxs fks es) = 1 + freshTysSize fts + freshTysSize fxs + freshRArgsSize fks + typeUnusedEsSize es
typeUnusedESize (TUCaseMatch e fr m u) = 1 + typeUnusedESize e + freshTySize fr + typeUnusedESize m + typeUnusedESize u
typeUnusedESize (TUCaseLit e fr as d) = 1 + typeUnusedESize e + freshTySize fr + typeUnusedEsSize as + typeUnusedESize d
typeUnusedESize (TUCase fq e fr as) = 1 + freshTySize fq + typeUnusedESize e + freshTySize fr + typeUnusedEsSize as
typeUnusedESize (TUCaseR fq fi e fc fr as) = 1 + freshTySize fq + freshTySize fi + typeUnusedESize e + freshCoSize fc + freshTySize fr + typeUnusedEsSize as
typeUnusedESize (TULet fm fa e b) = 1 + freshTySize fm + freshTySize fa + typeUnusedESize e + typeUnusedESize b
typeUnusedESize (TUFix fa e) = 1 + freshTySize fa + typeUnusedESize e
typeUnusedESize (TUTy ft) = 1 + freshTySize ft
typeUnusedESize (TUAbsurd fr fc) = 1 + freshTySize fr + freshCoSize fc
typeUnusedESize (TUSizeOrdLam fp b) = 1 + freshTySize fp + typeUnusedESize b
typeUnusedESize (TUSizeSubLam fa fb b) = 1 + freshTySize fa + freshTySize fb + typeUnusedESize b
typeUnusedESize (TUSizeOrdApp f fev) = 1 + typeUnusedESize f + freshSizeOrdSize fev
typeUnusedESize (TUSizeSubApp f fsc) = 1 + typeUnusedESize f + freshSizeSubSize fsc
typeUnusedESize (TUDelay fi ff b) = 1 + freshTySize fi + freshTySize ff + typeUnusedESize b
typeUnusedESize (TUForce fj fev d) = 1 + freshTySize fj + freshSizeOrdSize fev + typeUnusedESize d
typeUnusedESize (TUCoerceSize e fsc) = 1 + typeUnusedESize e + freshSizeSubSize fsc

typeUnusedEsSize :: TypeUnusedEs x es -> Int
typeUnusedEsSize TUNil = 1
typeUnusedEsSize (TUCons p ps) = 1 + typeUnusedESize p + typeUnusedEsSize ps

letIndexSize :: LetIndexOk mp body -> Int
letIndexSize LetIndexMany = 1
letIndexSize (LetIndexFresh tu) = 1 + typeUnusedESize tu

lookupSize :: Lookup xs i x -> Int
lookupSize LHere = 1
lookupSize (LThere l) = 1 + lookupSize l

lookupAlgSize :: LookupAlg sig d ks cs -> Int
lookupAlgSize (LookupAlg l AlgInd) = 1 + lookupSize l
lookupAlgSize (LookupAlg l AlgCo) = 1 + lookupSize l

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
funViewSize :: FunView t tm mp a b -> Int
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
matchSize (MatchPromoted ms) = 1 + matchesSize ms
missesSize :: MissesU ps args -> Int
missesSize (MissHere m) = 1 + missSize m
missesSize (MissThere ms) = 1 + missesSize ms
missSize :: MissU p u -> Int
missSize (MissHead (Is _) Refl neq) = 1 + neqSize neq
missSize (MissBelow (Is _) Refl m) = 1 + missesSize m
missSize (MissPromotedDecl neq) = 1 + neqSize neq
missSize (MissPromotedTag neq) = 1 + neqSize neq
missSize (MissPromotedBelow m) = 1 + missesSize m

-- | Force each step of the recorded package computation.
traceSize :: StepsTo sig g p q -> Int
traceSize StarRefl = 1
traceSize (StarStep s rest) = 1 + stepSize s + traceSize rest

-- | Force the concrete package value used by a replay.
observationSize :: PackedWitness sig g p schema w -> Int
observationSize (BareWitness v) = valueSize v
observationSize (CastWitness v tags) = valueSize v + sameKindTagSize tags

devoidCoSize :: DevoidCo m co -> Int
devoidCoSize (DCVar Refl) = 1
devoidCoSize DCRefl = 1
devoidCoSize (DCSym d) = 1 + devoidCoSize d
devoidCoSize (DCTrans d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCCon ds) = 1 + devoidCosSize ds
devoidCoSize DCFamily = 1
devoidCoSize (DCFamilyCong ds) = 1 + devoidCosSize ds
devoidCoSize (DCApp d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCCApp d0 d1 d2) = 1 + devoidCoSize d0 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCAppL d) = 1 + devoidCoSize d
devoidCoSize (DCAppR d) = 1 + devoidCoSize d
devoidCoSize (DCPro ds) = 1 + devoidCosSize ds
devoidCoSize DCStep = 1
devoidCoSize (DCNth d) = 1 + devoidCoSize d
devoidCoSize (DCCall ds) = 1 + devoidCosSize ds
devoidCoSize (DCFunExt f g p) = 1 + maskedTmSize f + maskedTmSize g + maskedTmSize p
devoidCoSize (DCCase r s ks) = 1 + devoidCoSize r + devoidCoSize s + devoidCosSize ks
devoidCoSize (DCCaseR i k1 k2 r s ks) = 1 + devoidCoSize i + devoidCoSize k1 + devoidCoSize k2 + devoidCoSize r + devoidCoSize s + devoidCosSize ks
devoidCoSize (DCFieldR kos r) = 1 + devoidRArgsSize kos + devoidRCoSize r
devoidCoSize (DCCoArrL r) = 1 + devoidRCoSize r
devoidCoSize (DCCoArrR r) = 1 + devoidRCoSize r
devoidCoSize (DCKindDom k) = 1 + devoidKCoSize k
devoidCoSize (DCMultMul d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCSelMult d) = 1 + devoidCoSize d
devoidCoSize (DCSelMultR d) = 1 + devoidRCoSize d
devoidCoSize (DCArr dp d1 d2) = 1 + devoidCoSize dp + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCAll d) = 1 + devoidCoSize d
devoidCoSize (DCAllD dm dk db) = 1 + devoidCoSize dm + devoidKCoSize dk + devoidCoSize db
devoidCoSize (DCExists d) = 1 + devoidCoSize d
devoidCoSize (DCPi d) = 1 + devoidCoSize d
devoidCoSize (DCPiD dp d1 d2) = 1 + devoidCoSize dp + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCCoArr d1 d2 d3) = 1 + devoidCoSize d1 + devoidCoSize d2 + devoidCoSize d3
devoidCoSize (DCPiDom d) = 1 + devoidCoSize d
devoidCoSize (DCDom d) = 1 + devoidCoSize d
devoidCoSize (DCCod d) = 1 + devoidCoSize d
devoidCoSize (DCInst d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCInstR d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCCoInst d0 d1 d2) = 1 + devoidCoSize d0 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCGRefl d) = 1 + devoidCoSize d
devoidCoSize (DCGReflFun k) = 1 + devoidKCoSize k
devoidCoSize (DCLam da db) = 1 + devoidCoSize da + devoidCoSize db
devoidCoSize (DCLamR da db) = 1 + devoidCoSize da + devoidCoSize db
devoidCoSize (DCTLam dk db) = 1 + devoidKCoSize dk + devoidCoSize db
devoidCoSize (DCCoLam d1 d2 db) = 1 + devoidCoSize d1 + devoidCoSize d2 + devoidCoSize db
devoidCoSize (DCFix da db) = 1 + devoidCoSize da + devoidCoSize db
devoidCoSize (DCLet da de db) = 1 + devoidCoSize da + devoidCoSize de + devoidCoSize db
devoidCoSize (DCAbsurd dr d1 d2) = 1 + devoidCoSize dr + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCSizeUp d) = 1 + devoidCoSize d
devoidCoSize (DCSizeUpDom d) = 1 + devoidCoSize d
devoidCoSize (DCSizeMax d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCSizeFin d) = 1 + devoidCoSize d
devoidCoSize (DCSizeFinDom d) = 1 + devoidCoSize d
devoidCoSize (DCSizeLt d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCSizeLe d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCSizeOrdL d) = 1 + devoidCoSize d
devoidCoSize (DCSizeOrdR d) = 1 + devoidCoSize d
devoidCoSize (DCSizeSub d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCSizeSubL d) = 1 + devoidCoSize d
devoidCoSize (DCSizeSubR d) = 1 + devoidCoSize d
devoidCoSize (DCDelayed d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCDelayedSize r) = 1 + devoidRCoSize r
devoidCoSize (DCDelayedFn r) = 1 + devoidRCoSize r
devoidCoSize (DCSizeArr d1 d2) = 1 + devoidCoSize d1 + devoidCoSize d2
devoidCoSize (DCSizeArrDom r) = 1 + devoidRCoSize r
devoidCoSize (DCSizeArrCod d) = 1 + devoidCoSize d

devoidKCoSize :: DevoidKCo m kco -> Int
devoidKCoSize DKCRefl = 1
devoidKCoSize (DKCSym k) = 1 + devoidKCoSize k
devoidKCoSize (DKCTrans k1 k2) = 1 + devoidKCoSize k1 + devoidKCoSize k2
devoidKCoSize (DKCTy c) = 1 + devoidCoSize c
devoidKCoSize (DKCFun dm k1 k2) = 1 + devoidCoSize dm + devoidKCoSize k1 + devoidKCoSize k2
devoidKCoSize (DKCCoFun d1 d2 k) = 1 + devoidCoSize d1 + devoidCoSize d2 + devoidKCoSize k
devoidKCoSize (DKCAllDom r) = 1 + devoidRCoSize r

devoidCosSize :: DevoidCos m cs -> Int
devoidCosSize DCsNil = 1
devoidCosSize (DCsCons d ds) = 1 + devoidCoSize d + devoidCosSize ds

devoidRCoSize :: DevoidRCo m rco -> Int
devoidRCoSize (DRCVar Refl) = 1
devoidRCoSize DRCRefl = 1
devoidRCoSize (DRCPackPush r) = 1 + devoidRCoSize r
devoidRCoSize DRCReplay = 1
devoidRCoSize (DRCSym r) = 1 + devoidRCoSize r
devoidRCoSize (DRCTrans r1 r2) = 1 + devoidRCoSize r1 + devoidRCoSize r2
devoidRCoSize (DRCSub d) = 1 + devoidCoSize d
devoidRCoSize (DRCSoloField d) = 1 + devoidRCoSize d
devoidRCoSize DRCNew = 1
devoidRCoSize (DRCArr dp r1 r2) = 1 + devoidCoSize dp + devoidRCoSize r1 + devoidRCoSize r2
devoidRCoSize (DRCAll r) = 1 + devoidRCoSize r
devoidRCoSize (DRCAllD dm dk dr) = 1 + devoidCoSize dm + devoidKCoSize dk + devoidRCoSize dr
devoidRCoSize (DRCExists r) = 1 + devoidRCoSize r
devoidRCoSize (DRCPi r) = 1 + devoidRCoSize r
devoidRCoSize (DRCPiD dp d r) = 1 + devoidCoSize dp + devoidCoSize d + devoidRCoSize r
devoidRCoSize (DRCCon rs) = 1 + devoidRArgsSize rs
devoidRCoSize (DRCApp r d) = 1 + devoidRCoSize r + devoidCoSize d
devoidRCoSize (DRCDom r) = 1 + devoidRCoSize r
devoidRCoSize (DRCCod r) = 1 + devoidRCoSize r
devoidRCoSize (DRCInst r) = 1 + devoidRCoSize r
devoidRCoSize (DRCInstK r) = 1 + devoidRCoSize r
devoidRCoSize (DRCInstArr r) = 1 + devoidRCoSize r
devoidRCoSize (DRCPiDom r) = 1 + devoidRCoSize r
devoidRCoSize (DRCFunDom r) = 1 + devoidRCoSize r
devoidRCoSize (DRCFunInst r) = 1 + devoidRCoSize r
devoidRCoSize (DRCInstR r) = 1 + devoidRCoSize r
devoidRCoSize (DRCCoInst r d) = 1 + devoidRCoSize r + devoidCoSize d
devoidRCoSize (DRCRCoArrL r) = 1 + devoidRCoSize r
devoidRCoSize (DRCRCoArrR r) = 1 + devoidRCoSize r
devoidRCoSize (DRCRCoInst r1 r2) = 1 + devoidRCoSize r1 + devoidRCoSize r2
devoidRCoSize (DRCField kos r) = 1 + devoidRArgsSize kos + devoidRCoSize r
devoidRCoSize (DRCSizeArr c1 r2) = 1 + devoidCoSize c1 + devoidRCoSize r2
devoidRCoSize (DRCSizeArrCod r) = 1 + devoidRCoSize r

devoidRArgSize :: DevoidRArg m rarg -> Int
devoidRArgSize (DRANom d) = 1 + devoidCoSize d
devoidRArgSize (DRARep r) = 1 + devoidRCoSize r
devoidRArgSize DRAPhant = 1
devoidRArgSize DRASizeOrd = 1
devoidRArgSize DRASizeSub = 1

devoidRArgsSize :: DevoidRArgs m rargs -> Int
devoidRArgsSize DRAsNil = 1
devoidRArgsSize (DRAsCons r rs) = 1 + devoidRArgSize r + devoidRArgsSize rs
