{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The types of a coercion, computed from its form. The step that pushes a
cast into a constructor uses them ('DHCore.Dep.Step.SPush',
'DHCore.Dep.Step.SPushRCon'). They are in a module of their own, because a
constructor type of the step relation mentions them, and GHC checks the
datatypes of a module before it certifies its functions.
-}
module DHCore.Dep.Ends (
    nthMay (..),
    lookupNthMay (..),
    conOf (..),
    fieldEnd (..),
    fieldEndR (..),
    fieldEndRR (..),
    coLeft (..),
    coRight (..),
    coLefts (..),
    coRights (..),
    rcoLeft (..),
    rcoRight (..),
    rcoArgLeft (..),
    rcoArgRight (..),
    rcoArgLefts (..),
    rcoArgRights (..),
    newRepEnd (..),
    newRepDecl (..),
    arrEnd (..),
    arrJust (..),
    allEnd (..),
    allFunFlagEnd (..),
    allIndexDomEnd (..),
    allFunBodyEnd (..),
    existsEnd (..),
    existsArg (..),
    piEnd (..),
    piDEndLeft (..),
    piDEndLeftJust (..),
    piDEndRight (..),
    piDEndRightJust (..),
    funInstEnd (..),
    funInstArg (..),
    domEnd (..),
    domArg (..),
    codEnd (..),
    codArg (..),
    instEnd (..),
    instEndM (..),
    instArg (..),
    instREnd (..),
    instREndM (..),
    instRArg (..),
    piDomEnd (..),
    piDomArg (..),
    instRLeftEnd (..),
    instRLeftArg (..),
    instRRightEnd (..),
    instRRightArg (..),
    coInstLeftEnd (..),
    rcoInstLeftEnd (..),
    coInstLeftArg (..),
    rcoInstLeftArg (..),
    coInstRightEnd (..),
    rcoInstRightEnd (..),
    coInstRightArg (..),
    rcoInstRightArg (..),
    coArrEndL (..),
    rcoArrEndL (..),
    coArrArgL (..),
    rcoArrArgL (..),
    coArrEndR (..),
    rcoArrEndR (..),
    coArrArgR (..),
    rcoArrArgR (..),
    allDomEnd (..),
    allDomArg (..),
    consEnd (..),
    consJust (..),
    conEnd (..),
    ruleAt (..),
    ruleAtLookup (..),
    familyRight (..),
    familyEnd (..),
    conEndOf (..),
    appEnd (..),
    appJust (..),
    appLEnd (..),
    appLArg (..),
    appREnd (..),
    appRArg (..),
    proEnd (..),
    nthEnd (..),
    nthArg (..),
    nthConSpine (..),
    fieldSpine (..),
    fieldSpineR (..),
    fieldSpineRR (..),
    pushXsOrd (..),
    pushKosOrd (..),
    pushEvidenceNom (..),
    pushEsOrd (..),
    pushXsOrdR (..),
    pushKosOrdR (..),
    pushEvidenceRep (..),
    pushEsOrdR (..),
    instSlotOf (..),
    instSlotDecl (..),
    instSlotCons (..),
    instSlotROf (..),
    instSlotRDecl (..),
    instSlotRCons (..),
    instSlotRROf (..),
    instSlotRRDecl (..),
    instSlotRRCons (..),
    consCon (..),
    fieldArg (..),
    fieldArgR (..),
    fieldArgRR (..),
    retainedCaseEnd (..),
    caseEnd (..),
    callEnd (..),
) where

import DHCore.Dep.Family.Equation (FamilyRule (..), patternArgs (..))
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The element at a position of a list, if the list is long enough.
nthMay :: List a -> Nat -> Maybe a
nthMay [] _ = Nothing
nthMay (x : _) Zero = Just x
nthMay (_ : xs) (Succ k) = nthMay xs k

-- | The position of a lookup agrees with 'nthMay'.
lookupNthMay :: Lookup xs k x -> nthMay xs k :~: Just x
lookupNthMay LHere = Refl
lookupNthMay (LThere l) = case lookupNthMay l of
    Refl -> Refl

-- | Constructor @j@ of datatype @d@.
conOf :: Sig -> Nat -> Nat -> Maybe Con
conOf sig d j = consCon (nthMay sig d) j

-- | See 'conOf'.
consCon :: Maybe Decl -> Nat -> Maybe Con
consCon Nothing _ = Nothing
consCon (Just (MkDecl _ cs)) j = nthMay cs j
consCon (Just (MkNewDecl _ _)) _ = Nothing
consCon (Just (MkFamilyDecl _ _ _)) _ = Nothing

{- | The existential types of a pushed constructor, by its tags: a 'TagTy'
existential (kind 'KType') stays unchanged, and a 'TagTyK' existential (kind
@KTy f@) is cast via 'CoField' at slot-type position @k@.
-}
pushXsOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List Ty -> List RArg -> List Expr -> List Ty
pushXsOrd [] _ _ _ _ _ _ _ = []
pushXsOrd (TagTy : ord) j co (x : xs) k xs0 kos0 es0 = x : pushXsOrd ord j co xs k xs0 kos0 es0
pushXsOrd (TagTy : ord) j co [] k xs0 kos0 es0 = pushXsOrd ord j co [] k xs0 kos0 es0
pushXsOrd (TagTyK : ord) j co (x : xs) k xs0 kos0 es0 =
    TTm (ECast (unreflect x) (CoField j k xs0 kos0 es0 co)) : pushXsOrd ord j co xs (Succ k) xs0 kos0 es0
pushXsOrd (TagTyK : ord) j co [] k xs0 kos0 es0 = pushXsOrd ord j co [] (Succ k) xs0 kos0 es0
pushXsOrd (TagTyArr : ord) j co (x : xs) k xs0 kos0 es0 =
    TCast x (RCoSym (RCoSub (CoField j k xs0 kos0 es0 co))) : pushXsOrd ord j co xs (Succ k) xs0 kos0 es0
pushXsOrd (TagTyArr : ord) j co [] k xs0 kos0 es0 = pushXsOrd ord j co [] (Succ k) xs0 kos0 es0
pushXsOrd (TagCo : ord) j co xs k xs0 kos0 es0 = pushXsOrd ord j co xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrd (TagTm : ord) j co xs k xs0 kos0 es0 = pushXsOrd ord j co xs (Succ k) xs0 kos0 es0
pushXsOrd (TagPrim : ord) j co xs k xs0 kos0 es0 = pushXsOrd ord j co xs (Succ k) xs0 kos0 es0
pushXsOrd (TagRet : ord) j co xs k xs0 kos0 es0 = pushXsOrd ord j co xs (Succ k) xs0 kos0 es0

{- | The equation coercions of a pushed constructor, by its tags: walk the
tags from slot type @k@ on. The last two lists are the full coercions and
fields, for the 'CoField' terms. See Note [The push into a GADT
constructor] in "DHCore.Dep.Step".
-}
pushKosOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List RArg
pushKosOrd [] _ _ _ _ _ _ _ _ = []
pushKosOrd (TagTy : ord) j co xs k kos es kos0 es0 = pushKosOrd ord j co xs k kos es kos0 es0
pushKosOrd (TagTyK : ord) j co xs k kos es kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagTyArr : ord) j co xs k kos es kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagCo : ord) j co xs k (c : kos) es kos0 es0 =
    pushEvidenceNom j co xs k kos0 es0 c : pushKosOrd ord j co xs (Succ (Succ k)) kos es kos0 es0
pushKosOrd (TagCo : ord) j co xs k [] es kos0 es0 = pushKosOrd ord j co xs (Succ (Succ k)) [] es kos0 es0
pushKosOrd (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagPrim : ord) j co xs k kos (_ : es) kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagTm : ord) j co xs k kos [] kos0 es0 = pushKosOrd ord j co xs (Succ k) kos [] kos0 es0
pushKosOrd (TagPrim : ord) j co xs k kos [] kos0 es0 = pushKosOrd ord j co xs (Succ k) kos [] kos0 es0
pushKosOrd (TagRet : ord) j co xs k kos (_ : es) kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagRet : ord) j co xs k kos [] kos0 es0 = pushKosOrd ord j co xs (Succ k) kos [] kos0 es0

-- | The fields of a pushed constructor, by its tags. See 'pushKosOrd'.
pushEsOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List Expr
pushEsOrd [] _ _ _ _ _ _ _ _ = []
pushEsOrd (TagTy : ord) j co xs k kos es kos0 es0 = pushEsOrd ord j co xs k kos es kos0 es0
pushEsOrd (TagTyK : ord) j co xs k kos es kos0 es0 = pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagTyArr : ord) j co xs k kos es kos0 es0 = pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagCo : ord) j co xs k (_ : kos) es kos0 es0 = pushEsOrd ord j co xs (Succ (Succ k)) kos es kos0 es0
pushEsOrd (TagCo : ord) j co xs k [] es kos0 es0 = pushEsOrd ord j co xs (Succ (Succ k)) [] es kos0 es0
pushEsOrd (TagTm : ord) j co xs k kos (e : es) kos0 es0 = ECast e (CoField j k xs kos0 es0 co) : pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagPrim : ord) j co xs k kos (e : es) kos0 es0 = e : pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagTm : ord) j co xs k kos [] kos0 es0 = pushEsOrd ord j co xs (Succ k) kos [] kos0 es0
pushEsOrd (TagPrim : ord) j co xs k kos [] kos0 es0 = pushEsOrd ord j co xs (Succ k) kos [] kos0 es0
pushEsOrd (TagRet : ord) j co xs k kos (e : es) kos0 es0 = ECast e (CoField j k xs kos0 es0 co) : pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagRet : ord) j co xs k kos [] kos0 es0 = pushEsOrd ord j co xs (Succ k) kos [] kos0 es0

-- | The existential types of a constructor pushed through a representational cast.
pushXsOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List Ty -> List RArg -> List Expr -> List Ty
pushXsOrdR [] _ _ _ _ _ _ _ = []
pushXsOrdR (TagTy : ord) j rco (x : xs) k xs0 kos0 es0 = x : pushXsOrdR ord j rco xs k xs0 kos0 es0
pushXsOrdR (TagTy : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] k xs0 kos0 es0
pushXsOrdR (TagTyK : ord) j rco (x : xs) k xs0 kos0 es0 =
    TTm (ECast (unreflect x) (CoFieldR j k xs0 kos0 es0 rco)) : pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyK : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyArr : ord) j rco (x : xs) k xs0 kos0 es0 =
    TCast x (RCoSym (RCoSub (CoFieldR j k xs0 kos0 es0 rco))) : pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyArr : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] (Succ k) xs0 kos0 es0
pushXsOrdR (TagCo : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdR (TagTm : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagPrim : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagRet : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0

-- | The equation coercions of a constructor pushed through a representational cast.
pushKosOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List RArg
pushKosOrdR [] _ _ _ _ _ _ _ _ = []
pushKosOrdR (TagTy : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs k kos es kos0 es0
pushKosOrdR (TagTyK : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagTyArr : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagCo : ord) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosOrdR ord j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosOrdR (TagCo : ord) j rco xs k [] es kos0 es0 = pushKosOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosOrdR (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagTm : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushKosOrdR (TagPrim : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushKosOrdR (TagRet : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagRet : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0

-- | The fields of a constructor pushed through a representational cast.
pushEsOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List Expr
pushEsOrdR [] _ _ _ _ _ _ _ _ = []
pushEsOrdR (TagTy : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs k kos es kos0 es0
pushEsOrdR (TagTyK : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagTyArr : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = pushEsOrdR ord j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsOrdR (TagCo : ord) j rco xs k [] es kos0 es0 = pushEsOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsOrdR (TagTm : ord) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagPrim : ord) j rco xs k kos (e : es) kos0 es0 = e : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagTm : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushEsOrdR (TagPrim : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushEsOrdR (TagRet : ord) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagRet : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0

{- | The types of a coercion, computed from its form, if it has no coercion
variable on its spine and each decomposition meets an application. The rule
for 'CoTrans' does not compare the middle types; the coercion judgment does.
See Note [Reduction with expressions in types].
-}
coLeft :: Sig -> Co -> Maybe Ty
coLeft _ (CoVar _) = Nothing
coLeft _ (CoRefl t) = Just t
coLeft sig (CoSym co) = coRight sig co
coLeft sig (CoTrans c1 _) = coLeft sig c1
coLeft _ (CoFamily f _ _ as) = Just (TFam f as)
coLeft sig (CoFamilyCong f cs) = familyEnd f (coLefts sig cs)
coLeft sig (CoCon d kos) = conEnd d (coLefts sig kos)
coLeft sig (CoApp c1 c2) = appEnd (coLeft sig c1) (coLeft sig c2)
coLeft sig (CoAppL co) = appLEnd (coLeft sig co)
coLeft sig (CoAppR co) = appREnd (coLeft sig co)
coLeft sig (CoPro d i ts kos) = proEnd d i ts (coLefts sig kos)
coLeft _ (CoStep e _) = Just (TTm e)
coLeft sig (CoNth k co) = nthEnd k (coLeft sig co)
coLeft sig (CoField j k xs kos es co) = fieldEnd sig j k xs kos es (coLeft sig co)
coLeft sig (CoCaseR i k1 _ r s ks) = retainedCaseEnd (coLeft sig i) k1 (coLeft sig r) (coLeft sig s) (coLefts sig ks)
coLeft sig (CoCase r s ks) = caseEnd (coLeft sig r) (coLeft sig s) (coLefts sig ks)
coLeft sig (CoCall f kos) = callEnd f (coLefts sig kos)
coLeft sig (CoFieldR j k xs kos es rco) = fieldEnd sig j k xs kos es (rcoLeft sig rco)
coLeft sig (CoCoArrL rco) = coArrEndL (rcoLeft sig rco)
coLeft sig (CoCoArrR rco) = coArrEndR (rcoLeft sig rco)
coLeft sig (CoAllDom rco) = allDomEnd (rcoLeft sig rco)
coLeft sig (CoArr mf c1 c2) = arrEnd mf (coLeft sig c1) (coLeft sig c2)
coLeft sig (CoAllFunBody mf fc a b r) = allFunBodyEnd mf a b r (coLeft sig fc)
coLeft sig (CoAllIndexDom mf m dc r) = allIndexDomEnd mf m r (coLeft sig dc)
coLeft sig (CoAllFunFlag mf fc a b r) = allFunFlagEnd mf a b r (coLeft sig fc)
coLeft sig (CoAll mf k co) = allEnd mf k (coLeft sig co)
coLeft sig (CoExists flag scoped) = existsEnd flag (coLeft sig scoped)
coLeft sig (CoPi vl _ a co) = piEnd vl a (coLeft sig co)
coLeft sig (CoPiD vl _ c1 c2) = piDEndLeft vl (coLeft sig c1) (coLeft sig c2)
coLeft sig (CoPiDom co) = piDomEnd (coLeft sig co)
coLeft sig (CoDom co) = domEnd (coLeft sig co)
coLeft sig (CoCod co) = codEnd (coLeft sig co)
coLeft sig (CoInst co arg) = instEndM (coLeft sig arg) (coLeft sig co)
coLeft sig (CoInstR co arg) = instREndM (coLeft sig arg) (coLeft sig co)
coLeft sig (CoCoInst co c1 _) = coInstRightEnd c1 (coLeft sig co)
coLeft _ (CoGReflFun t _) = Just t
coLeft _ (CoGRefl t _) = Just t

-- | See 'coLeft'.
coRight :: Sig -> Co -> Maybe Ty
coRight _ (CoVar _) = Nothing
coRight _ (CoRefl t) = Just t
coRight sig (CoSym co) = coLeft sig co
coRight sig (CoTrans _ c2) = coRight sig c2
coRight sig (CoFamily f i ts _) = familyRight (ruleAt sig f i) ts
coRight sig (CoFamilyCong f cs) = familyEnd f (coRights sig cs)
coRight sig (CoCon d kos) = conEnd d (coRights sig kos)
coRight sig (CoApp c1 c2) = appEnd (coRight sig c1) (coRight sig c2)
coRight sig (CoAppL co) = appLEnd (coRight sig co)
coRight sig (CoAppR co) = appREnd (coRight sig co)
coRight sig (CoPro d i ts kos) = proEnd d i ts (coRights sig kos)
coRight _ (CoStep _ e') = Just (reflect e')
coRight sig (CoNth k co) = nthEnd k (coRight sig co)
coRight sig (CoField j k xs kos es co) = fieldEndR sig j k co xs kos es (coRight sig co)
coRight sig (CoCaseR i _ k2 r s ks) = retainedCaseEnd (coRight sig i) k2 (coRight sig r) (coRight sig s) (coRights sig ks)
coRight sig (CoCase r s ks) = caseEnd (coRight sig r) (coRight sig s) (coRights sig ks)
coRight sig (CoCall f kos) = callEnd f (coRights sig kos)
coRight sig (CoFieldR j k xs kos es rco) = fieldEndRR sig j k rco xs kos es (rcoRight sig rco)
coRight sig (CoCoArrL rco) = coArrEndL (rcoRight sig rco)
coRight sig (CoCoArrR rco) = coArrEndR (rcoRight sig rco)
coRight sig (CoAllDom rco) = allDomEnd (rcoRight sig rco)
coRight sig (CoArr mf c1 c2) = arrEnd mf (coRight sig c1) (coRight sig c2)
coRight sig (CoAllFunBody mf fc a b r) = allFunBodyEnd mf a b (instTy (shiftTy (Succ Zero) r) (TCast (TVar Zero) (shiftRCo Zero (RCoSub (CoAllFunFlag mf fc a b TMatchability))))) (coRight sig fc)
coRight sig (CoAllIndexDom mf m dc r) = allIndexDomEnd mf m r (coRight sig dc)
coRight sig (CoAllFunFlag mf fc a b r) = allFunFlagEnd mf a b r (coRight sig fc)
coRight sig (CoAll mf k co) = allEnd mf k (coRight sig co)
coRight sig (CoExists flag scoped) = existsEnd flag (coRight sig scoped)
coRight sig (CoPi _ vr a co) = piEnd vr a (coRight sig co)
coRight sig (CoPiD _ vr c1 c2) = piDEndRight vr c1 (coRight sig c1) (coRight sig c2)
coRight sig (CoPiDom co) = piDomEnd (coRight sig co)
coRight sig (CoDom co) = domEnd (coRight sig co)
coRight sig (CoCod co) = codEnd (coRight sig co)
coRight sig (CoInst co arg) = instEndM (coRight sig arg) (coRight sig co)
coRight sig (CoInstR co arg) = instREndM (coRight sig arg) (coRight sig co)
coRight sig (CoCoInst co _ c2) = coInstRightEnd c2 (coRight sig co)
coRight _ (CoGReflFun t co) = Just (TCast t co)
coRight _ (CoGRefl t co) = Just (TTm (ECast (unreflect t) co))

-- | The left type of a representational coercion, computed from its form.
rcoLeft :: Sig -> RCo -> Maybe Ty
rcoLeft _ (RCoPackPush a b _ _) = Just a
rcoLeft _ (RCoReplay l r _ _) = Just l
rcoLeft _ (RCoRefl t) = Just t
rcoLeft _ (RCoVar _) = Nothing
rcoLeft sig (RCoSym r) = rcoRight sig r
rcoLeft sig (RCoTrans r1 _) = rcoLeft sig r1
rcoLeft sig (RCoSub co) = coLeft sig co
rcoLeft _ (RCoNew d ts) = Just (tConApp d ts)
rcoLeft sig (RCoArr mf r1 r2) = arrEnd mf (rcoLeft sig r1) (rcoLeft sig r2)
rcoLeft sig (RCoAll mf k r) = allEnd mf k (rcoLeft sig r)
rcoLeft sig (RCoExists flag scoped) = existsEnd flag (rcoLeft sig scoped)
rcoLeft sig (RCoPi vl _ a r) = piEnd vl a (rcoLeft sig r)
rcoLeft sig (RCoPiD vl _ r1 r2) = piDEndLeft vl (coLeft sig r1) (rcoLeft sig r2)
rcoLeft sig (RCoCon d rargs) = conEnd d (rcoArgLefts sig rargs)
rcoLeft sig (RCoApp r co) = appEnd (rcoLeft sig r) (coLeft sig co)
rcoLeft sig (RCoFunDom r) = domEnd (rcoLeft sig r)
rcoLeft sig (RCoFunInst r e) = funInstEnd (ECastR e (RCoSym (RCoFunDom r))) (rcoLeft sig r)
rcoLeft sig (RCoDom r) = domEnd (rcoLeft sig r)
rcoLeft sig (RCoCod r) = codEnd (rcoLeft sig r)
rcoLeft sig (RCoInst r t) = instEnd t (rcoLeft sig r)
rcoLeft sig (RCoInstK r t) = instEnd (TTm (ECast (unreflect t) (CoSym (CoAllDom r)))) (rcoLeft sig r)
rcoLeft sig (RCoInstArr r t) = instEnd (TCast t r) (rcoLeft sig r)
rcoLeft sig (RCoPiDom r) = piDomEnd (rcoLeft sig r)
rcoLeft sig (RCoInstR r e) = instRLeftEnd r e (rcoLeft sig r)
rcoLeft sig (RCoCoInst r co) = coInstLeftEnd r co (rcoLeft sig r)
rcoLeft sig (RCoRCoInst r co) = rcoInstLeftEnd r co (rcoLeft sig r)
rcoLeft sig (RCoRCoArrL r) = rcoArrEndL (rcoLeft sig r)
rcoLeft sig (RCoRCoArrR r) = rcoArrEndR (rcoLeft sig r)
rcoLeft sig (RCoField j k xs kos es r) = fieldEnd sig j k xs kos es (rcoLeft sig r)

-- | The right type of a representational coercion, computed from its form.
rcoRight :: Sig -> RCo -> Maybe Ty
rcoRight _ (RCoPackPush a b _ _) = Just b
rcoRight _ (RCoReplay l r _ _) = Just r
rcoRight _ (RCoRefl t) = Just t
rcoRight _ (RCoVar _) = Nothing
rcoRight sig (RCoSym r) = rcoLeft sig r
rcoRight sig (RCoTrans _ r2) = rcoRight sig r2
rcoRight sig (RCoSub co) = coRight sig co
rcoRight sig (RCoNew d ts) = newRepEnd sig d ts
rcoRight sig (RCoArr mf r1 r2) = arrEnd mf (rcoRight sig r1) (rcoRight sig r2)
rcoRight sig (RCoAll mf k r) = allEnd mf k (rcoRight sig r)
rcoRight sig (RCoExists flag scoped) = existsEnd flag (rcoRight sig scoped)
rcoRight sig (RCoPi _ vr a r) = piEnd vr a (rcoRight sig r)
rcoRight sig (RCoPiD _ vr r1 r2) = piDEndRight vr r1 (coRight sig r1) (rcoRight sig r2)
rcoRight sig (RCoCon d rargs) = conEnd d (rcoArgRights sig rargs)
rcoRight sig (RCoApp r co) = appEnd (rcoRight sig r) (coRight sig co)
rcoRight sig (RCoFunDom r) = domEnd (rcoRight sig r)
rcoRight sig (RCoFunInst r e) = funInstEnd e (rcoRight sig r)
rcoRight sig (RCoDom r) = domEnd (rcoRight sig r)
rcoRight sig (RCoCod r) = codEnd (rcoRight sig r)
rcoRight sig (RCoInst r t) = instEnd t (rcoRight sig r)
rcoRight sig (RCoInstK r t) = instEnd t (rcoRight sig r)
rcoRight sig (RCoInstArr r t) = instEnd t (rcoRight sig r)
rcoRight sig (RCoPiDom r) = piDomEnd (rcoRight sig r)
rcoRight sig (RCoInstR r e) = instRRightEnd e (rcoRight sig r)
rcoRight sig (RCoCoInst r co) = coInstRightEnd co (rcoRight sig r)
rcoRight sig (RCoRCoInst r co) = rcoInstRightEnd co (rcoRight sig r)
rcoRight sig (RCoRCoArrL r) = rcoArrEndL (rcoRight sig r)
rcoRight sig (RCoRCoArrR r) = rcoArrEndR (rcoRight sig r)
rcoRight sig (RCoField j k xs kos es r) = fieldEndRR sig j k r xs kos es (rcoRight sig r)

-- | Left type of one 'RArg'.
rcoArgLeft :: Sig -> RArg -> Maybe Ty
rcoArgLeft sig (RANom co) = coLeft sig co
rcoArgLeft sig (RARep r) = rcoLeft sig r
rcoArgLeft _ (RAPhant t1 _) = Just t1

-- | Right type of one 'RArg'.
rcoArgRight :: Sig -> RArg -> Maybe Ty
rcoArgRight sig (RANom co) = coRight sig co
rcoArgRight sig (RARep r) = rcoRight sig r
rcoArgRight _ (RAPhant _ t2) = Just t2

-- | 'rcoArgLeft' on a list.
rcoArgLefts :: Sig -> List RArg -> Maybe (List Ty)
rcoArgLefts _ [] = Just []
rcoArgLefts sig (a : as) = consEnd (rcoArgLeft sig a) (rcoArgLefts sig as)

-- | 'rcoArgRight' on a list.
rcoArgRights :: Sig -> List RArg -> Maybe (List Ty)
rcoArgRights _ [] = Just []
rcoArgRights sig (a : as) = consEnd (rcoArgRight sig a) (rcoArgRights sig as)

-- | Instantiated representation type of a newtype declaration.
newRepEnd :: Sig -> Nat -> List Ty -> Maybe Ty
newRepEnd sig d ts = newRepDecl (nthMay sig d) ts

-- | See 'newRepEnd'.
newRepDecl :: Maybe Decl -> List Ty -> Maybe Ty
newRepDecl Nothing _ = Nothing
newRepDecl (Just (MkDecl _ _)) _ = Nothing
newRepDecl (Just (MkFamilyDecl _ _ _)) _ = Nothing
newRepDecl (Just (MkNewDecl _ rep)) ts = Just (substParams (revTys ts) rep)

-- | Arrow type from two optional types.
arrEnd :: Ty -> Maybe Ty -> Maybe Ty -> Maybe Ty
arrEnd mf Nothing _ = Nothing
arrEnd mf (Just a) mb = arrJust mf a mb

-- | See 'arrEnd'.
arrJust :: Ty -> Ty -> Maybe Ty -> Maybe Ty
arrJust mf _ Nothing = Nothing
arrJust mf a (Just b) = Just (TArr mf a b)

-- | Universal type from an optional body.
allEnd :: Ty -> Kind -> Maybe Ty -> Maybe Ty
allEnd mf _ Nothing = Nothing
allEnd mf k (Just b) = Just (TAll mf k b)

-- | Convert a universal endpoint to an existential with the same binder and payload.
existsEnd :: ExistsFlag -> Maybe Ty -> Maybe Ty
existsEnd _ Nothing = Nothing
existsEnd flag (Just t) = existsArg flag t

-- | Build one forall endpoint with its body in the corresponding binder context.
allFunBodyEnd :: Ty -> Kind -> Kind -> Ty -> Maybe Ty -> Maybe Ty
allFunBodyEnd _ _ _ _ Nothing = Nothing
allFunBodyEnd mf a b r (Just m) = Just (TAll mf (KFun m a b) r)

-- | Build the constant forall endpoint from one index-domain endpoint.
allIndexDomEnd :: Ty -> Ty -> Ty -> Maybe Ty -> Maybe Ty
allIndexDomEnd _ _ _ Nothing = Nothing
allIndexDomEnd mf m r (Just a) = Just (TAll mf (KFun m (KTy a) KType) (shiftTy Zero r))

-- | Build the constant-body forall endpoint from its flag coercion endpoint.
allFunFlagEnd :: Ty -> Kind -> Kind -> Ty -> Maybe Ty -> Maybe Ty
allFunFlagEnd _ _ _ _ Nothing = Nothing
allFunFlagEnd mf a b r (Just m) = Just (TAll mf (KFun m a b) (shiftTy Zero r))

-- | Extract the binder and payload for 'existsEnd'.
existsArg :: ExistsFlag -> Ty -> Maybe Ty
existsArg flag (TAll (TTm (EMatch Unmatchable)) k b) = Just (TExists flag k b)
existsArg _ (TAll _ _ _) = Nothing
existsArg _ (TVar _) = Nothing
existsArg _ TMatchability = Nothing
existsArg _ (TPrim _) = Nothing
existsArg _ (THidden _) = Nothing
existsArg _ (TFam _ _) = Nothing
existsArg _ (TArr _ _ _) = Nothing
existsArg _ (TExists _ _ _) = Nothing
existsArg _ (TPi _ _ _) = Nothing
existsArg _ (TCoArr _ _ _) = Nothing
existsArg _ (TCoArrR _ _ _) = Nothing
existsArg _ (TCon _) = Nothing
existsArg _ (TApp _ _) = Nothing
existsArg _ (TCast _ _) = Nothing
existsArg _ (TCo _) = Nothing
existsArg _ (TPro _ _ _ _) = Nothing
existsArg _ (TTm _) = Nothing

-- | Dependent function type from an optional body.
piEnd :: RetVis -> Ty -> Maybe Ty -> Maybe Ty
piEnd _ _ Nothing = Nothing
piEnd vis a (Just b) = Just (mkRetFun vis a b)

-- | Left endpoint of 'CoPiD' or 'RCoPiD'.
piDEndLeft :: RetVis -> Maybe Ty -> Maybe Ty -> Maybe Ty
piDEndLeft _ Nothing _ = Nothing
piDEndLeft vis (Just a) mb = piEnd vis a mb

-- | See 'piDEndLeft'.
piDEndLeftJust :: RetVis -> Ty -> Maybe Ty -> Maybe Ty
piDEndLeftJust _ _ Nothing = Nothing
piDEndLeftJust vis a (Just b) = Just (mkRetFun vis a b)

-- | Right endpoint of 'CoPiD'.
piDEndRight :: RetVis -> Co -> Maybe Ty -> Maybe Ty -> Maybe Ty
piDEndRight _ _ Nothing _ = Nothing
piDEndRight vis c1 (Just a2) mb = piDEndRightJust vis c1 a2 mb

-- | See 'piDEndRight'.
piDEndRightJust :: RetVis -> Co -> Ty -> Maybe Ty -> Maybe Ty
piDEndRightJust _ _ _ Nothing = Nothing
piDEndRightJust vis c1 a2 (Just b2) =
    Just (mkRetFun vis a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))))

-- | Domain of an optional arrow type.
domEnd :: Maybe Ty -> Maybe Ty
domEnd Nothing = Nothing
domEnd (Just t) = domArg t

-- | See 'domEnd'.
domArg :: Ty -> Maybe Ty
domArg (TArr _ a _) = Just a
domArg (TVar _) = Nothing
domArg TMatchability = Nothing
domArg (TPrim _) = Nothing
domArg (THidden _) = Nothing
domArg (TFam _ _) = Nothing
domArg (TExists _ _ _) = Nothing
domArg (TAll _ _ _) = Nothing
domArg (TPi _ a _) = Just a
domArg (TCoArr _ _ _) = Nothing
domArg (TCoArrR _ _ _) = Nothing
domArg (TCon _) = Nothing
domArg (TApp _ _) = Nothing
domArg (TCast _ _) = Nothing
domArg (TCo _) = Nothing
domArg (TPro _ _ _ _) = Nothing
domArg (TTm _) = Nothing

-- | Codomain of an optional arrow type.
codEnd :: Maybe Ty -> Maybe Ty
codEnd Nothing = Nothing
codEnd (Just t) = codArg t

-- | See 'codEnd'.
codArg :: Ty -> Maybe Ty
codArg (TArr _ _ b) = Just b
codArg (TVar _) = Nothing
codArg TMatchability = Nothing
codArg (TPrim _) = Nothing
codArg (THidden _) = Nothing
codArg (TFam _ _) = Nothing
codArg (TExists _ _ _) = Nothing
codArg (TAll _ _ _) = Nothing
codArg (TPi _ _ _) = Nothing
codArg (TCoArr _ _ _) = Nothing
codArg (TCoArrR _ _ _) = Nothing
codArg (TCon _) = Nothing
codArg (TApp _ _) = Nothing
codArg (TCast _ _) = Nothing
codArg (TCo _) = Nothing
codArg (TPro _ _ _ _) = Nothing
codArg (TTm _) = Nothing

-- | Instantiation of an optional universal type.
instEnd :: Ty -> Maybe Ty -> Maybe Ty
instEnd _ Nothing = Nothing
instEnd t (Just u) = instArg t u

-- | Instantiation of an optional universal type at an optional argument type.
instEndM :: Maybe Ty -> Maybe Ty -> Maybe Ty
instEndM Nothing _ = Nothing
instEndM (Just t) mu = instEnd t mu

-- | See 'instEnd'.
instArg :: Ty -> Ty -> Maybe Ty
instArg t (TAll _ _ b) = Just (instTy b t)
instArg _ (TVar _) = Nothing
instArg _ TMatchability = Nothing
instArg _ (TPrim _) = Nothing
instArg _ (THidden _) = Nothing
instArg _ (TFam _ _) = Nothing
instArg _ (TExists _ _ _) = Nothing
instArg _ (TArr _ _ _) = Nothing
instArg _ (TPi _ _ _) = Nothing
instArg _ (TCoArr _ _ _) = Nothing
instArg _ (TCoArrR _ _ _) = Nothing
instArg _ (TCon _) = Nothing
instArg _ (TApp _ _) = Nothing
instArg _ (TCast _ _) = Nothing
instArg _ (TCo _) = Nothing
instArg _ (TPro _ _ _ _) = Nothing
instArg _ (TTm _) = Nothing

-- | Instantiation of an optional retained function type at a type.
instREnd :: Ty -> Maybe Ty -> Maybe Ty
instREnd _ Nothing = Nothing
instREnd t (Just u) = instRArg t u

-- | Instantiation of an optional retained function type at an optional argument type.
instREndM :: Maybe Ty -> Maybe Ty -> Maybe Ty
instREndM Nothing _ = Nothing
instREndM (Just t) mu = instREnd t mu

-- | See 'instREnd'.
instRArg :: Ty -> Ty -> Maybe Ty
instRArg t (TPi _ _ b) = Just (instTy b t)
instRArg _ (TVar _) = Nothing
instRArg _ TMatchability = Nothing
instRArg _ (TPrim _) = Nothing
instRArg _ (THidden _) = Nothing
instRArg _ (TFam _ _) = Nothing
instRArg _ (TExists _ _ _) = Nothing
instRArg _ (TArr _ _ _) = Nothing
instRArg _ (TAll _ _ _) = Nothing
instRArg _ (TCoArr _ _ _) = Nothing
instRArg _ (TCoArrR _ _ _) = Nothing
instRArg _ (TCon _) = Nothing
instRArg _ (TApp _ _) = Nothing
instRArg _ (TCast _ _) = Nothing
instRArg _ (TCo _) = Nothing
instRArg _ (TPro _ _ _ _) = Nothing
instRArg _ (TTm _) = Nothing

-- | Domain of an optional dependent function type.
piDomEnd :: Maybe Ty -> Maybe Ty
piDomEnd Nothing = Nothing
piDomEnd (Just t) = piDomArg t

-- | See 'piDomEnd'.
piDomArg :: Ty -> Maybe Ty
piDomArg (TPi _ a _) = Just a
piDomArg (TVar _) = Nothing
piDomArg TMatchability = Nothing
piDomArg (TPrim _) = Nothing
piDomArg (THidden _) = Nothing
piDomArg (TFam _ _) = Nothing
piDomArg (TExists _ _ _) = Nothing
piDomArg (TArr _ _ _) = Nothing
piDomArg (TAll _ _ _) = Nothing
piDomArg (TCoArr _ _ _) = Nothing
piDomArg (TCoArrR _ _ _) = Nothing
piDomArg (TCon _) = Nothing
piDomArg (TApp _ _) = Nothing
piDomArg (TCast _ _) = Nothing
piDomArg (TCo _) = Nothing
piDomArg (TPro _ _ _ _) = Nothing
piDomArg (TTm _) = Nothing

-- | Left endpoint of 'RCoInstR'.
instRLeftEnd :: RCo -> Expr -> Maybe Ty -> Maybe Ty
instRLeftEnd _ _ Nothing = Nothing
instRLeftEnd r e (Just t) = instRLeftArg r e t

-- | See 'instRLeftEnd'.
instRLeftArg :: RCo -> Expr -> Ty -> Maybe Ty
instRLeftArg r e (TPi _ _ b) = Just (instTm b (ECastR e (RCoSym (RCoPiDom r))))
instRLeftArg _ _ (TVar _) = Nothing
instRLeftArg _ _ TMatchability = Nothing
instRLeftArg _ _ (TPrim _) = Nothing
instRLeftArg _ _ (THidden _) = Nothing
instRLeftArg _ _ (TFam _ _) = Nothing
instRLeftArg _ _ (TExists _ _ _) = Nothing
instRLeftArg _ _ (TArr _ _ _) = Nothing
instRLeftArg _ _ (TAll _ _ _) = Nothing
instRLeftArg _ _ (TCoArr _ _ _) = Nothing
instRLeftArg _ _ (TCoArrR _ _ _) = Nothing
instRLeftArg _ _ (TCon _) = Nothing
instRLeftArg _ _ (TApp _ _) = Nothing
instRLeftArg _ _ (TCast _ _) = Nothing
instRLeftArg _ _ (TCo _) = Nothing
instRLeftArg _ _ (TPro _ _ _ _) = Nothing
instRLeftArg _ _ (TTm _) = Nothing

-- | Right endpoint of 'RCoInstR'.
instRRightEnd :: Expr -> Maybe Ty -> Maybe Ty
instRRightEnd _ Nothing = Nothing
instRRightEnd e (Just t) = instRRightArg e t

-- | See 'instRRightEnd'.
instRRightArg :: Expr -> Ty -> Maybe Ty
instRRightArg e (TPi _ _ b) = Just (instTm b e)
instRRightArg _ (TVar _) = Nothing
instRRightArg _ TMatchability = Nothing
instRRightArg _ (TPrim _) = Nothing
instRRightArg _ (THidden _) = Nothing
instRRightArg _ (TFam _ _) = Nothing
instRRightArg _ (TExists _ _ _) = Nothing
instRRightArg _ (TArr _ _ _) = Nothing
instRRightArg _ (TAll _ _ _) = Nothing
instRRightArg _ (TCoArr _ _ _) = Nothing
instRRightArg _ (TCoArrR _ _ _) = Nothing
instRRightArg _ (TCon _) = Nothing
instRRightArg _ (TApp _ _) = Nothing
instRRightArg _ (TCast _ _) = Nothing
instRRightArg _ (TCo _) = Nothing
instRRightArg _ (TPro _ _ _ _) = Nothing
instRRightArg _ (TTm _) = Nothing

-- | Instantiate the scoped result of a term function.
funInstEnd :: Expr -> Maybe Ty -> Maybe Ty
funInstEnd _ Nothing = Nothing
funInstEnd e (Just t) = funInstArg e t

-- | See 'funInstEnd'.
funInstArg :: Expr -> Ty -> Maybe Ty
funInstArg e (TPi _ _ b) = Just (instTm b e)
funInstArg _ (TVar _) = Nothing
funInstArg _ TMatchability = Nothing
funInstArg _ (TPrim _) = Nothing
funInstArg _ (THidden _) = Nothing
funInstArg _ (TFam _ _) = Nothing
funInstArg _ (TExists _ _ _) = Nothing
funInstArg e (TArr _ _ b) = Just (instTm (shiftTy Zero b) e)
funInstArg _ (TAll _ _ _) = Nothing
funInstArg _ (TCoArr _ _ _) = Nothing
funInstArg _ (TCoArrR _ _ _) = Nothing
funInstArg _ (TCon _) = Nothing
funInstArg _ (TApp _ _) = Nothing
funInstArg _ (TCast _ _) = Nothing
funInstArg _ (TCo _) = Nothing
funInstArg _ (TPro _ _ _ _) = Nothing
funInstArg _ (TTm _) = Nothing

-- | Left endpoint of 'RCoCoInst'.
coInstLeftEnd :: RCo -> Co -> Maybe Ty -> Maybe Ty
coInstLeftEnd _ _ Nothing = Nothing
coInstLeftEnd r co (Just t) = coInstLeftArg r co t

-- | See 'coInstLeftEnd'.
coInstLeftArg :: RCo -> Co -> Ty -> Maybe Ty
coInstLeftArg r co (TCoArr _ _ b) =
    Just (instCo b (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r)))))
coInstLeftArg _ _ (TCoArrR _ _ _) = Nothing
coInstLeftArg _ _ (TVar _) = Nothing
coInstLeftArg _ _ TMatchability = Nothing
coInstLeftArg _ _ (TPrim _) = Nothing
coInstLeftArg _ _ (THidden _) = Nothing
coInstLeftArg _ _ (TFam _ _) = Nothing
coInstLeftArg _ _ (TExists _ _ _) = Nothing
coInstLeftArg _ _ (TArr _ _ _) = Nothing
coInstLeftArg _ _ (TAll _ _ _) = Nothing
coInstLeftArg _ _ (TPi _ _ _) = Nothing
coInstLeftArg _ _ (TCon _) = Nothing
coInstLeftArg _ _ (TApp _ _) = Nothing
coInstLeftArg _ _ (TCast _ _) = Nothing
coInstLeftArg _ _ (TCo _) = Nothing
coInstLeftArg _ _ (TPro _ _ _ _) = Nothing
coInstLeftArg _ _ (TTm _) = Nothing

-- | Right endpoint of 'RCoCoInst'.
coInstRightEnd :: Co -> Maybe Ty -> Maybe Ty
coInstRightEnd _ Nothing = Nothing
coInstRightEnd co (Just t) = coInstRightArg co t

-- | See 'coInstRightEnd'.
coInstRightArg :: Co -> Ty -> Maybe Ty
coInstRightArg co (TCoArr _ _ b) = Just (instCo b co)
coInstRightArg _ (TCoArrR _ _ _) = Nothing
coInstRightArg _ (TVar _) = Nothing
coInstRightArg _ TMatchability = Nothing
coInstRightArg _ (TPrim _) = Nothing
coInstRightArg _ (THidden _) = Nothing
coInstRightArg _ (TFam _ _) = Nothing
coInstRightArg _ (TExists _ _ _) = Nothing
coInstRightArg _ (TArr _ _ _) = Nothing
coInstRightArg _ (TAll _ _ _) = Nothing
coInstRightArg _ (TPi _ _ _) = Nothing
coInstRightArg _ (TCon _) = Nothing
coInstRightArg _ (TApp _ _) = Nothing
coInstRightArg _ (TCast _ _) = Nothing
coInstRightArg _ (TCo _) = Nothing
coInstRightArg _ (TPro _ _ _ _) = Nothing
coInstRightArg _ (TTm _) = Nothing

-- | Left index endpoint of an optional 'TCoArr'.
coArrEndL :: Maybe Ty -> Maybe Ty
coArrEndL Nothing = Nothing
coArrEndL (Just t) = coArrArgL t

-- | See 'coArrEndL'.
coArrArgL :: Ty -> Maybe Ty
coArrArgL (TCoArr t1 _ _) = Just t1
coArrArgL (TCoArrR _ _ _) = Nothing
coArrArgL (TVar _) = Nothing
coArrArgL TMatchability = Nothing
coArrArgL (TPrim _) = Nothing
coArrArgL (THidden _) = Nothing
coArrArgL (TFam _ _) = Nothing
coArrArgL (TExists _ _ _) = Nothing
coArrArgL (TArr _ _ _) = Nothing
coArrArgL (TAll _ _ _) = Nothing
coArrArgL (TPi _ _ _) = Nothing
coArrArgL (TCon _) = Nothing
coArrArgL (TApp _ _) = Nothing
coArrArgL (TCast _ _) = Nothing
coArrArgL (TCo _) = Nothing
coArrArgL (TPro _ _ _ _) = Nothing
coArrArgL (TTm _) = Nothing

-- | Right index endpoint of an optional 'TCoArr'.
coArrEndR :: Maybe Ty -> Maybe Ty
coArrEndR Nothing = Nothing
coArrEndR (Just t) = coArrArgR t

-- | See 'coArrEndR'.
coArrArgR :: Ty -> Maybe Ty
coArrArgR (TCoArr _ t2 _) = Just t2
coArrArgR (TCoArrR _ _ _) = Nothing
coArrArgR (TVar _) = Nothing
coArrArgR TMatchability = Nothing
coArrArgR (TPrim _) = Nothing
coArrArgR (THidden _) = Nothing
coArrArgR (TFam _ _) = Nothing
coArrArgR (TExists _ _ _) = Nothing
coArrArgR (TArr _ _ _) = Nothing
coArrArgR (TAll _ _ _) = Nothing
coArrArgR (TPi _ _ _) = Nothing
coArrArgR (TCon _) = Nothing
coArrArgR (TApp _ _) = Nothing
coArrArgR (TCast _ _) = Nothing
coArrArgR (TCo _) = Nothing
coArrArgR (TPro _ _ _ _) = Nothing
coArrArgR (TTm _) = Nothing

-- | Domain type of an optional 'TAll' at 'KTy'.
allDomEnd :: Maybe Ty -> Maybe Ty
allDomEnd Nothing = Nothing
allDomEnd (Just t) = allDomArg t

-- | See 'allDomEnd'.
allDomArg :: Ty -> Maybe Ty
allDomArg (TAll _ (KTy a) _) = Just a
allDomArg (TAll _ KType _) = Nothing
allDomArg (TAll _ (KUnboxed _) _) = Nothing
allDomArg (TAll _ (KFun _ _ _) _) = Nothing
allDomArg (TVar _) = Nothing
allDomArg TMatchability = Nothing
allDomArg (TPrim _) = Nothing
allDomArg (THidden _) = Nothing
allDomArg (TFam _ _) = Nothing
allDomArg (TExists _ _ _) = Nothing
allDomArg (TArr _ _ _) = Nothing
allDomArg (TPi _ _ _) = Nothing
allDomArg (TCoArr _ _ _) = Nothing
allDomArg (TCoArrR _ _ _) = Nothing
allDomArg (TCon _) = Nothing
allDomArg (TApp _ _) = Nothing
allDomArg (TCast _ _) = Nothing
allDomArg (TCo _) = Nothing
allDomArg (TPro _ _ _ _) = Nothing
allDomArg (TTm _) = Nothing

-- | Curried type application from two optional types.
appEnd :: Maybe Ty -> Maybe Ty -> Maybe Ty
appEnd Nothing _ = Nothing
appEnd (Just f) ma = appJust f ma

-- | See 'appEnd'.
appJust :: Ty -> Maybe Ty -> Maybe Ty
appJust _ Nothing = Nothing
appJust f (Just a) = Just (TApp f a)

-- | Function part of an optional curried type application.
appLEnd :: Maybe Ty -> Maybe Ty
appLEnd Nothing = Nothing
appLEnd (Just t) = appLArg t

-- | See 'appLEnd'.
appLArg :: Ty -> Maybe Ty
appLArg (TApp f _) = Just f
appLArg (TVar _) = Nothing
appLArg TMatchability = Nothing
appLArg (TPrim _) = Nothing
appLArg (THidden _) = Nothing
appLArg (TFam _ _) = Nothing
appLArg (TExists _ _ _) = Nothing
appLArg (TArr _ _ _) = Nothing
appLArg (TAll _ _ _) = Nothing
appLArg (TPi _ _ _) = Nothing
appLArg (TCoArr _ _ _) = Nothing
appLArg (TCoArrR _ _ _) = Nothing
appLArg (TCon _) = Nothing
appLArg (TCast _ _) = Nothing
appLArg (TCo _) = Nothing
appLArg (TPro _ _ _ _) = Nothing
appLArg (TTm _) = Nothing

-- | Argument part of an optional curried type application.
appREnd :: Maybe Ty -> Maybe Ty
appREnd Nothing = Nothing
appREnd (Just t) = appRArg t

-- | See 'appREnd'.
appRArg :: Ty -> Maybe Ty
appRArg (TApp _ a) = Just a
appRArg (TVar _) = Nothing
appRArg TMatchability = Nothing
appRArg (TPrim _) = Nothing
appRArg (THidden _) = Nothing
appRArg (TFam _ _) = Nothing
appRArg (TExists _ _ _) = Nothing
appRArg (TArr _ _ _) = Nothing
appRArg (TAll _ _ _) = Nothing
appRArg (TPi _ _ _) = Nothing
appRArg (TCoArr _ _ _) = Nothing
appRArg (TCoArrR _ _ _) = Nothing
appRArg (TCon _) = Nothing
appRArg (TCast _ _) = Nothing
appRArg (TCo _) = Nothing
appRArg (TPro _ _ _ _) = Nothing
appRArg (TTm _) = Nothing

-- | The type of a call at the types of its arguments, if they exist.
callEnd :: Expr -> Maybe (List Ty) -> Maybe Ty
callEnd _ Nothing = Nothing
callEnd f (Just ts) = Just (reflect (applyArgs f (unreflects ts)))

-- | 'coLeft' on each coercion of a list.
coLefts :: Sig -> List Co -> Maybe (List Ty)
coLefts _ [] = Just []
coLefts sig (co : kos) = consEnd (coLeft sig co) (coLefts sig kos)

-- | 'coRight' on each coercion of a list.
coRights :: Sig -> List Co -> Maybe (List Ty)
coRights _ [] = Just []
coRights sig (co : kos) = consEnd (coRight sig co) (coRights sig kos)

-- | Add a type to a list of types, if both exist.
consEnd :: Maybe Ty -> Maybe (List Ty) -> Maybe (List Ty)
consEnd Nothing _ = Nothing
consEnd (Just t) ts = consJust t ts

-- | See 'consEnd'.
consJust :: Ty -> Maybe (List Ty) -> Maybe (List Ty)
consJust _ Nothing = Nothing
consJust t (Just ts) = Just (t : ts)

-- | A datatype applied to types, if they exist.
conEnd :: Nat -> Maybe (List Ty) -> Maybe Ty
conEnd _ Nothing = Nothing
conEnd d (Just ts) = Just (tConApp d ts)

-- | Decompose an optional type as a curried type-constructor spine.
conEndOf :: Maybe Ty -> ConSpine
conEndOf Nothing = NoConSpine
conEndOf (Just t) = tConSpine t

-- | A promoted constructor applied to type arguments and field types, if they exist.
proEnd :: Nat -> Nat -> List Ty -> Maybe (List Ty) -> Maybe Ty
proEnd _ _ _ Nothing = Nothing
proEnd d i ts (Just fs) = Just (TPro d i ts fs)

-- | Argument @k@ of an application.
nthEnd :: Nat -> Maybe Ty -> Maybe Ty
nthEnd _ Nothing = Nothing
nthEnd k (Just t) = nthArg k t

-- | Argument @k@ of a decomposed type-constructor spine.
nthConSpine :: Nat -> ConSpine -> Maybe Ty
nthConSpine _ NoConSpine = Nothing
nthConSpine _ IsCastSpine = Nothing
nthConSpine k (IsConSpine _ ts) = nthMay ts k

-- | See 'nthEnd'.
nthArg :: Nat -> Ty -> Maybe Ty
nthArg k (TApp f a) = nthConSpine k (tConSpine (TApp f a))
nthArg k (TPro _ _ _ fs) = nthMay fs k
nthArg _ (TCon _) = Nothing
nthArg _ (TCast _ _) = Nothing
nthArg _ (TCo _) = Nothing
nthArg _ (TVar _) = Nothing
nthArg _ TMatchability = Nothing
nthArg _ (TPrim _) = Nothing
nthArg _ (THidden _) = Nothing
nthArg _ (TFam _ _) = Nothing
nthArg _ (TExists _ _ _) = Nothing
nthArg _ (TArr _ _ _) = Nothing
nthArg _ (TAll _ _ _) = Nothing
nthArg _ (TPi _ _ _) = Nothing
nthArg _ (TCoArr _ _ _) = Nothing
nthArg _ (TCoArrR _ _ _) = Nothing
nthArg _ (TTm _) = Nothing

{- | The left type of slot @k@ of constructor @j@ at the arguments of a
datatype type, the existential types @xs@ and the fields @es@: the slot
type instantiated in the exact reversed environment before slot @k@
('instSlotAt').
-}
fieldEnd :: Sig -> Nat -> Nat -> List Ty -> List RArg -> List Expr -> Maybe Ty -> Maybe Ty
fieldEnd _ _ _ _ _ _ Nothing = Nothing
fieldEnd sig j k xs kos es (Just t) = fieldArg sig j k xs kos es t

-- | See 'fieldEnd'.
fieldSpine :: Sig -> Nat -> Nat -> List Ty -> List RArg -> List Expr -> ConSpine -> Maybe Ty
fieldSpine _ _ _ _ _ _ NoConSpine = Nothing
fieldSpine _ _ _ _ _ _ IsCastSpine = Nothing
fieldSpine sig j k xs kos es (IsConSpine d ts) = instSlotOf sig d j k (revTys ts) xs kos es

-- | See 'fieldEnd'.
fieldArg :: Sig -> Nat -> Nat -> List Ty -> List RArg -> List Expr -> Ty -> Maybe Ty
fieldArg sig j k xs kos es t = fieldSpine sig j k xs kos es (tConSpine t)

-- | Instantiate slot @k@ of constructor @j@ of datatype @d@ from reversed parameter types @env@.
instSlotOf :: Sig -> Nat -> Nat -> Nat -> List Ty -> List Ty -> List RArg -> List Expr -> Maybe Ty
instSlotOf [] _ _ _ _ _ _ _ = Nothing
instSlotOf (decl : _) Zero j k env xs kos es = instSlotDecl decl j k env xs kos es
instSlotOf (_ : sig) (Succ d) j k env xs kos es = instSlotOf sig d j k env xs kos es

-- | See 'instSlotOf'.
instSlotDecl :: Decl -> Nat -> Nat -> List Ty -> List Ty -> List RArg -> List Expr -> Maybe Ty
instSlotDecl (MkDecl _ cs) j k env xs kos es = instSlotCons cs j k env xs kos es
instSlotDecl (MkNewDecl _ _) _ _ _ _ _ _ = Nothing
instSlotDecl (MkFamilyDecl _ _ _) _ _ _ _ _ _ = Nothing

-- | See 'instSlotOf'.
instSlotCons :: List Con -> Nat -> Nat -> List Ty -> List Ty -> List RArg -> List Expr -> Maybe Ty
instSlotCons [] _ _ _ _ _ _ = Nothing
instSlotCons (MkCon slots : _) Zero k env xs kos es = instSlotAt slots k (tyArgs env) xs kos es
instSlotCons (_ : cs) (Succ j) k env xs kos es = instSlotCons cs j k env xs kos es

{- | The right type of slot @k@ of constructor @j@: the slot type at the
new parameters and at the pushed existentials ('pushXsOrd') and pushed fields
('pushEsOrd').
-}
fieldEndR :: Sig -> Nat -> Nat -> Co -> List Ty -> List RArg -> List Expr -> Maybe Ty -> Maybe Ty
fieldEndR _ _ _ _ _ _ _ Nothing = Nothing
fieldEndR sig j k co xs kos es (Just t) = fieldArgR sig j k co xs kos es t

-- | See 'fieldEndR'.
fieldSpineR :: Sig -> Nat -> Nat -> Co -> List Ty -> List RArg -> List Expr -> ConSpine -> Maybe Ty
fieldSpineR _ _ _ _ _ _ _ NoConSpine = Nothing
fieldSpineR _ _ _ _ _ _ _ IsCastSpine = Nothing
fieldSpineR sig j k co xs kos es (IsConSpine d ts) = instSlotROf sig d j k (revTys ts) co xs kos es

-- | See 'fieldEndR'.
fieldArgR :: Sig -> Nat -> Nat -> Co -> List Ty -> List RArg -> List Expr -> Ty -> Maybe Ty
fieldArgR sig j k co xs kos es t = fieldSpineR sig j k co xs kos es (tConSpine t)

-- | Instantiate slot @k@ at the pushed existentials and fields. See 'instSlotOf'.
instSlotROf :: Sig -> Nat -> Nat -> Nat -> List Ty -> Co -> List Ty -> List RArg -> List Expr -> Maybe Ty
instSlotROf [] _ _ _ _ _ _ _ _ = Nothing
instSlotROf (decl : _) Zero j k env co xs kos es = instSlotRDecl decl j k env co xs kos es
instSlotROf (_ : sig) (Succ d) j k env co xs kos es = instSlotROf sig d j k env co xs kos es

-- | See 'instSlotROf'.
instSlotRDecl :: Decl -> Nat -> Nat -> List Ty -> Co -> List Ty -> List RArg -> List Expr -> Maybe Ty
instSlotRDecl (MkDecl _ cs) j k env co xs kos es = instSlotRCons cs Zero j k env co xs kos es
instSlotRDecl (MkNewDecl _ _) _ _ _ _ _ _ _ = Nothing
instSlotRDecl (MkFamilyDecl _ _ _) _ _ _ _ _ _ _ = Nothing

-- | See 'instSlotROf'.
instSlotRCons :: List Con -> Nat -> Nat -> Nat -> List Ty -> Co -> List Ty -> List RArg -> List Expr -> Maybe Ty
instSlotRCons [] _ _ _ _ _ _ _ _ = Nothing
instSlotRCons (MkCon slots : _) j Zero k env co xs kos es =
    instSlotAt
        slots
        k
        (tyArgs env)
        (pushXsOrd (slotOrder slots) j co xs Zero xs kos es)
        (pushKosOrd (slotOrder slots) j co xs Zero kos es kos es)
        (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
instSlotRCons (_ : cs) j (Succ i) k env co xs kos es = instSlotRCons cs (Succ j) i k env co xs kos es

-- | The right type of slot @k@ of constructor @j@ under a representational push.
fieldEndRR :: Sig -> Nat -> Nat -> RCo -> List Ty -> List RArg -> List Expr -> Maybe Ty -> Maybe Ty
fieldEndRR _ _ _ _ _ _ _ Nothing = Nothing
fieldEndRR sig j k rco xs kos es (Just t) = fieldArgRR sig j k rco xs kos es t

-- | See 'fieldEndRR'.
fieldSpineRR :: Sig -> Nat -> Nat -> RCo -> List Ty -> List RArg -> List Expr -> ConSpine -> Maybe Ty
fieldSpineRR _ _ _ _ _ _ _ NoConSpine = Nothing
fieldSpineRR _ _ _ _ _ _ _ IsCastSpine = Nothing
fieldSpineRR sig j k rco xs kos es (IsConSpine d ts) = instSlotRROf sig d j k (revTys ts) rco xs kos es

-- | See 'fieldEndRR'.
fieldArgRR :: Sig -> Nat -> Nat -> RCo -> List Ty -> List RArg -> List Expr -> Ty -> Maybe Ty
fieldArgRR sig j k rco xs kos es t = fieldSpineRR sig j k rco xs kos es (tConSpine t)

-- | Instantiate slot @k@ at the representationally pushed existentials and fields. See 'instSlotOf'.
instSlotRROf :: Sig -> Nat -> Nat -> Nat -> List Ty -> RCo -> List Ty -> List RArg -> List Expr -> Maybe Ty
instSlotRROf [] _ _ _ _ _ _ _ _ = Nothing
instSlotRROf (decl : _) Zero j k env rco xs kos es = instSlotRRDecl decl j k env rco xs kos es
instSlotRROf (_ : sig) (Succ d) j k env rco xs kos es = instSlotRROf sig d j k env rco xs kos es

-- | See 'instSlotRROf'.
instSlotRRDecl :: Decl -> Nat -> Nat -> List Ty -> RCo -> List Ty -> List RArg -> List Expr -> Maybe Ty
instSlotRRDecl (MkDecl _ cs) j k env rco xs kos es = instSlotRRCons cs Zero j k env rco xs kos es
instSlotRRDecl (MkNewDecl _ _) _ _ _ _ _ _ _ = Nothing
instSlotRRDecl (MkFamilyDecl _ _ _) _ _ _ _ _ _ _ = Nothing

-- | See 'instSlotRROf'.
instSlotRRCons :: List Con -> Nat -> Nat -> Nat -> List Ty -> RCo -> List Ty -> List RArg -> List Expr -> Maybe Ty
instSlotRRCons [] _ _ _ _ _ _ _ _ = Nothing
instSlotRRCons (MkCon slots : _) j Zero k env rco xs kos es =
    instSlotAt
        slots
        k
        (tyArgs env)
        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
        (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
instSlotRRCons (_ : cs) j (Succ i) k env rco xs kos es = instSlotRRCons cs (Succ j) i k env rco xs kos es

-- | Reconstruct an endpoint when all component coercions have endpoints.
caseEnd :: Maybe Ty -> Maybe Ty -> Maybe (List Ty) -> Maybe Ty
caseEnd (Just r) (Just s) (Just as) = Just (TTm (caseTerm r s as))
caseEnd _ _ _ = Nothing

-- | Compute one endpoint of retained case congruence.
retainedCaseEnd :: Maybe Ty -> Co -> Maybe Ty -> Maybe Ty -> Maybe (List Ty) -> Maybe Ty
retainedCaseEnd (Just i) k (Just r) (Just s) (Just as) = Just (TTm (retainedCaseTerm i k r s as))
retainedCaseEnd _ _ _ _ _ = Nothing

-- | Read an endpoint of a representational equality binder.
rcoInstLeftEnd :: RCo -> RCo -> Maybe Ty -> Maybe Ty
rcoInstLeftEnd _ _ Nothing = Nothing
rcoInstLeftEnd r co (Just t) = rcoInstLeftArg r co t

rcoInstLeftArg :: RCo -> RCo -> Ty -> Maybe Ty
rcoInstLeftArg r co (TCoArrR _ _ b) = Just (instRCo b (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r)))))
rcoInstLeftArg _ _ _ = Nothing

-- | Read an endpoint of a representational equality binder.
rcoInstRightEnd :: RCo -> Maybe Ty -> Maybe Ty
rcoInstRightEnd _ Nothing = Nothing
rcoInstRightEnd r (Just t) = rcoInstRightArg r t

rcoInstRightArg :: RCo -> Ty -> Maybe Ty
rcoInstRightArg co (TCoArrR _ _ b) = Just (instRCo b co)
rcoInstRightArg _ _ = Nothing

-- | Read an endpoint of a representational equality binder.
rcoArrEndL :: Maybe Ty -> Maybe Ty
rcoArrEndL Nothing = Nothing
rcoArrEndL (Just t) = rcoArrArgL t

rcoArrArgL :: Ty -> Maybe Ty
rcoArrArgL (TCoArrR t _ _) = Just t
rcoArrArgL _ = Nothing

-- | Read an endpoint of a representational equality binder.
rcoArrEndR :: Maybe Ty -> Maybe Ty
rcoArrEndR Nothing = Nothing
rcoArrEndR (Just t) = rcoArrArgR t

rcoArrArgR :: Ty -> Maybe Ty
rcoArrArgR (TCoArrR _ t _) = Just t
rcoArrArgR _ = Nothing

-- | Transport equality evidence with the endpoint projections at its role.
pushEvidenceNom :: Nat -> Co -> List Ty -> Nat -> List RArg -> List Expr -> RArg -> RArg
pushEvidenceNom j co xs k kos0 es0 (RANom c) = RANom (CoTrans (CoSym (CoField j k xs kos0 es0 co)) (CoTrans c (CoField j (Succ k) xs kos0 es0 co)))
pushEvidenceNom j co xs k kos0 es0 (RARep c) = RARep (RCoTrans (RCoSym (RCoSub (CoField j k xs kos0 es0 co))) (RCoTrans c (RCoSub (CoField j (Succ k) xs kos0 es0 co))))
pushEvidenceNom _ _ _ _ _ _ (RAPhant t u) = RAPhant t u

-- | Transport equality evidence with the endpoint projections at its role.
pushEvidenceRep :: Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> RArg -> RArg
pushEvidenceRep j rco xs k kos0 es0 (RANom c) = RANom (CoTrans (CoSym (CoFieldR j k xs kos0 es0 rco)) (CoTrans c (CoFieldR j (Succ k) xs kos0 es0 rco)))
pushEvidenceRep j rco xs k kos0 es0 (RARep c) = RARep (RCoTrans (RCoSym (RCoField j k xs kos0 es0 rco)) (RCoTrans c (RCoField j (Succ k) xs kos0 es0 rco)))
pushEvidenceRep _ _ _ _ _ _ (RAPhant t u) = RAPhant t u

-- | Instantiate the right endpoint from the registered branch.
familyRight :: Maybe FamilyRule -> List Ty -> Maybe Ty
familyRight Nothing _ = Nothing
familyRight (Just (MkFamilyRule _ _ rhs)) ts = Just (substParams (revTys ts) rhs)

familyEnd :: Nat -> Maybe (List Ty) -> Maybe Ty
familyEnd _ Nothing = Nothing
familyEnd f (Just ts) = Just (TFam f ts)

-- | Look up one family equation without relying on type-function composition.
ruleAt :: Sig -> Nat -> Nat -> Maybe FamilyRule
ruleAt [] _ _ = Nothing
ruleAt (MkDecl _ _ : _) Zero _ = Nothing
ruleAt (MkNewDecl _ _ : _) Zero _ = Nothing
ruleAt (MkFamilyDecl _ _ rules : _) Zero i = nthMay rules i
ruleAt (_ : ds) (Succ f) i = ruleAt ds f i

-- | The executable lookup retrieves exactly the equation certified by both indices.
ruleAtLookup :: foreach (sig :: Sig) -> Lookup sig f (MkFamilyDecl ks mode rules) -> Lookup rules i rule -> ruleAt sig f i :~: Just rule
ruleAtLookup [] member _ = case member of {}
ruleAtLookup (d : ds) member p = case d of
    MkDecl _ _ -> case member of
        LThere l -> ruleAtLookup ds l p
    MkNewDecl _ _ -> case member of
        LThere l -> ruleAtLookup ds l p
    MkFamilyDecl _ _ _ -> case member of
        LHere -> lookupNthMay p
        LThere l -> ruleAtLookup ds l p
