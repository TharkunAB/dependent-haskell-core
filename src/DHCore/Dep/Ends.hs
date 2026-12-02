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
    piEnd (..),
    domEnd (..),
    domArg (..),
    codEnd (..),
    codArg (..),
    instEnd (..),
    instArg (..),
    piDomEnd (..),
    piDomArg (..),
    instRLeftEnd (..),
    instRLeftArg (..),
    instRRightEnd (..),
    instRRightArg (..),
    coInstLeftEnd (..),
    coInstLeftArg (..),
    coInstRightEnd (..),
    coInstRightArg (..),
    coArrEndL (..),
    coArrArgL (..),
    coArrEndR (..),
    coArrArgR (..),
    allDomEnd (..),
    allDomArg (..),
    consEnd (..),
    consJust (..),
    conEnd (..),
    proEnd (..),
    nthEnd (..),
    nthArg (..),
    pushKosOrd (..),
    pushEsOrd (..),
    pushKosOrdR (..),
    pushEsOrdR (..),
    fieldOf (..),
    fieldAtCon (..),
    envTysOf (..),
    envTysDecl (..),
    envTysCons (..),
    envTysROf (..),
    envTysRDecl (..),
    envTysRCons (..),
    envTysRROf (..),
    envTysRRDecl (..),
    envTysRRCons (..),
    consCon (..),
    fieldArg (..),
    fieldArgR (..),
    fieldArgRR (..),
    paramsEnd (..),
    callEnd (..),
) where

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

{- | The equation coercions of a pushed constructor, by its tags: walk the
tags from slot type @k@ on. The last two lists are the full coercions and
fields, for the 'CoField' terms. See Note [The push into a GADT
constructor] in "DHCore.Dep.Step".
-}
pushKosOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List Co -> List Expr -> List Co -> List Expr -> List Co
pushKosOrd [] _ _ _ _ _ _ _ _ = []
pushKosOrd (TagTy : ord) j co xs k kos es kos0 es0 = pushKosOrd ord j co xs k kos es kos0 es0
pushKosOrd (TagCo : ord) j co xs k (c : kos) es kos0 es0 =
    CoTrans (CoSym (CoField j k xs kos0 es0 co)) (CoTrans c (CoField j (Succ k) xs kos0 es0 co)) : pushKosOrd ord j co xs (Succ (Succ k)) kos es kos0 es0
pushKosOrd (TagCo : ord) j co xs k [] es kos0 es0 = pushKosOrd ord j co xs (Succ (Succ k)) [] es kos0 es0
pushKosOrd (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagTm : ord) j co xs k kos [] kos0 es0 = pushKosOrd ord j co xs (Succ k) kos [] kos0 es0
pushKosOrd (TagRet : ord) j co xs k kos (_ : es) kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagRet : ord) j co xs k kos [] kos0 es0 = pushKosOrd ord j co xs (Succ k) kos [] kos0 es0

-- | The fields of a pushed constructor, by its tags. See 'pushKosOrd'.
pushEsOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List Co -> List Expr -> List Co -> List Expr -> List Expr
pushEsOrd [] _ _ _ _ _ _ _ _ = []
pushEsOrd (TagTy : ord) j co xs k kos es kos0 es0 = pushEsOrd ord j co xs k kos es kos0 es0
pushEsOrd (TagCo : ord) j co xs k (_ : kos) es kos0 es0 = pushEsOrd ord j co xs (Succ (Succ k)) kos es kos0 es0
pushEsOrd (TagCo : ord) j co xs k [] es kos0 es0 = pushEsOrd ord j co xs (Succ (Succ k)) [] es kos0 es0
pushEsOrd (TagTm : ord) j co xs k kos (e : es) kos0 es0 = ECast e (CoField j k xs kos0 es0 co) : pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagTm : ord) j co xs k kos [] kos0 es0 = pushEsOrd ord j co xs (Succ k) kos [] kos0 es0
pushEsOrd (TagRet : ord) j co xs k kos (e : es) kos0 es0 = ECast e (CoField j k xs kos0 es0 co) : pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagRet : ord) j co xs k kos [] kos0 es0 = pushEsOrd ord j co xs (Succ k) kos [] kos0 es0

-- | The equation coercions of a constructor pushed through a representational cast.
pushKosOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List Co -> List Expr -> List Co -> List Expr -> List Co
pushKosOrdR [] _ _ _ _ _ _ _ _ = []
pushKosOrdR (TagTy : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs k kos es kos0 es0
pushKosOrdR (TagCo : ord) j rco xs k (c : kos) es kos0 es0 =
    CoTrans (CoSym (CoFieldR j k xs kos0 es0 rco)) (CoTrans c (CoFieldR j (Succ k) xs kos0 es0 rco)) : pushKosOrdR ord j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosOrdR (TagCo : ord) j rco xs k [] es kos0 es0 = pushKosOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosOrdR (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagTm : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushKosOrdR (TagRet : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagRet : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0

-- | The fields of a constructor pushed through a representational cast.
pushEsOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List Co -> List Expr -> List Co -> List Expr -> List Expr
pushEsOrdR [] _ _ _ _ _ _ _ _ = []
pushEsOrdR (TagTy : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs k kos es kos0 es0
pushEsOrdR (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = pushEsOrdR ord j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsOrdR (TagCo : ord) j rco xs k [] es kos0 es0 = pushEsOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsOrdR (TagTm : ord) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagTm : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0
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
coLeft sig (CoCon d kos) = conEnd d (coLefts sig kos)
coLeft sig (CoPro d i ts kos) = proEnd d i ts (coLefts sig kos)
coLeft _ (CoStep e _) = Just (TTm e)
coLeft sig (CoNth k co) = nthEnd k (coLeft sig co)
coLeft sig (CoField j k xs _ es co) = fieldEnd sig j k xs es (coLeft sig co)
coLeft sig (CoCall f kos) = callEnd f (coLefts sig kos)
coLeft sig (CoFieldR j k xs _ es rco) = fieldEnd sig j k xs es (rcoLeft sig rco)
coLeft sig (CoCoArrL rco) = coArrEndL (rcoLeft sig rco)
coLeft sig (CoCoArrR rco) = coArrEndR (rcoLeft sig rco)
coLeft sig (CoAllDom rco) = allDomEnd (rcoLeft sig rco)
coLeft sig (CoArr c1 c2) = arrEnd (coLeft sig c1) (coLeft sig c2)
coLeft sig (CoAll k co) = allEnd k (coLeft sig co)
coLeft sig (CoPi a co) = piEnd a (coLeft sig co)
coLeft sig (CoDom co) = domEnd (coLeft sig co)
coLeft sig (CoCod co) = codEnd (coLeft sig co)
coLeft sig (CoInst co t) = instEnd t (coLeft sig co)

-- | See 'coLeft'.
coRight :: Sig -> Co -> Maybe Ty
coRight _ (CoVar _) = Nothing
coRight _ (CoRefl t) = Just t
coRight sig (CoSym co) = coLeft sig co
coRight sig (CoTrans _ c2) = coRight sig c2
coRight sig (CoCon d kos) = conEnd d (coRights sig kos)
coRight sig (CoPro d i ts kos) = proEnd d i ts (coRights sig kos)
coRight _ (CoStep _ e') = Just (reflect e')
coRight sig (CoNth k co) = nthEnd k (coRight sig co)
coRight sig (CoField j k xs kos es co) = fieldEndR sig j k co xs kos es (coRight sig co)
coRight sig (CoCall f kos) = callEnd f (coRights sig kos)
coRight sig (CoFieldR j k xs kos es rco) = fieldEndRR sig j k rco xs kos es (rcoRight sig rco)
coRight sig (CoCoArrL rco) = coArrEndL (rcoRight sig rco)
coRight sig (CoCoArrR rco) = coArrEndR (rcoRight sig rco)
coRight sig (CoAllDom rco) = allDomEnd (rcoRight sig rco)
coRight sig (CoArr c1 c2) = arrEnd (coRight sig c1) (coRight sig c2)
coRight sig (CoAll k co) = allEnd k (coRight sig co)
coRight sig (CoPi a co) = piEnd a (coRight sig co)
coRight sig (CoDom co) = domEnd (coRight sig co)
coRight sig (CoCod co) = codEnd (coRight sig co)
coRight sig (CoInst co t) = instEnd t (coRight sig co)

-- | The left type of a representational coercion, computed from its form.
rcoLeft :: Sig -> RCo -> Maybe Ty
rcoLeft _ (RCoRefl t) = Just t
rcoLeft sig (RCoSym r) = rcoRight sig r
rcoLeft sig (RCoTrans r1 _) = rcoLeft sig r1
rcoLeft sig (RCoSub co) = coLeft sig co
rcoLeft _ (RCoNew d ts) = Just (TCon d ts)
rcoLeft sig (RCoArr r1 r2) = arrEnd (rcoLeft sig r1) (rcoLeft sig r2)
rcoLeft sig (RCoAll k r) = allEnd k (rcoLeft sig r)
rcoLeft sig (RCoPi a r) = piEnd a (rcoLeft sig r)
rcoLeft sig (RCoCon d rargs) = conEnd d (rcoArgLefts sig rargs)
rcoLeft sig (RCoDom r) = domEnd (rcoLeft sig r)
rcoLeft sig (RCoCod r) = codEnd (rcoLeft sig r)
rcoLeft sig (RCoInst r t) = instEnd t (rcoLeft sig r)
rcoLeft sig (RCoInstK r t) = instEnd (TTm (ECast (unreflect t) (CoSym (CoAllDom r)))) (rcoLeft sig r)
rcoLeft sig (RCoPiDom r) = piDomEnd (rcoLeft sig r)
rcoLeft sig (RCoInstR r e) = instRLeftEnd r e (rcoLeft sig r)
rcoLeft sig (RCoCoInst r co) = coInstLeftEnd r co (rcoLeft sig r)
rcoLeft sig (RCoField j k xs _ es r) = fieldEnd sig j k xs es (rcoLeft sig r)

-- | The right type of a representational coercion, computed from its form.
rcoRight :: Sig -> RCo -> Maybe Ty
rcoRight _ (RCoRefl t) = Just t
rcoRight sig (RCoSym r) = rcoLeft sig r
rcoRight sig (RCoTrans _ r2) = rcoRight sig r2
rcoRight sig (RCoSub co) = coRight sig co
rcoRight sig (RCoNew d ts) = newRepEnd sig d ts
rcoRight sig (RCoArr r1 r2) = arrEnd (rcoRight sig r1) (rcoRight sig r2)
rcoRight sig (RCoAll k r) = allEnd k (rcoRight sig r)
rcoRight sig (RCoPi a r) = piEnd a (rcoRight sig r)
rcoRight sig (RCoCon d rargs) = conEnd d (rcoArgRights sig rargs)
rcoRight sig (RCoDom r) = domEnd (rcoRight sig r)
rcoRight sig (RCoCod r) = codEnd (rcoRight sig r)
rcoRight sig (RCoInst r t) = instEnd t (rcoRight sig r)
rcoRight sig (RCoInstK r t) = instEnd t (rcoRight sig r)
rcoRight sig (RCoPiDom r) = piDomEnd (rcoRight sig r)
rcoRight sig (RCoInstR r e) = instRRightEnd e (rcoRight sig r)
rcoRight sig (RCoCoInst r co) = coInstRightEnd co (rcoRight sig r)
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
newRepDecl (Just (MkNewDecl _ rep)) ts = Just (substParams ts rep)

-- | Arrow type from two optional types.
arrEnd :: Maybe Ty -> Maybe Ty -> Maybe Ty
arrEnd Nothing _ = Nothing
arrEnd (Just a) mb = arrJust a mb

-- | See 'arrEnd'.
arrJust :: Ty -> Maybe Ty -> Maybe Ty
arrJust _ Nothing = Nothing
arrJust a (Just b) = Just (TArr a b)

-- | Universal type from an optional body.
allEnd :: Kind -> Maybe Ty -> Maybe Ty
allEnd _ Nothing = Nothing
allEnd k (Just b) = Just (TAll k b)

-- | Dependent function type from an optional body.
piEnd :: Ty -> Maybe Ty -> Maybe Ty
piEnd _ Nothing = Nothing
piEnd a (Just b) = Just (TPi a b)

-- | Domain of an optional arrow type.
domEnd :: Maybe Ty -> Maybe Ty
domEnd Nothing = Nothing
domEnd (Just t) = domArg t

-- | See 'domEnd'.
domArg :: Ty -> Maybe Ty
domArg (TArr a _) = Just a
domArg (TVar _) = Nothing
domArg (TAll _ _) = Nothing
domArg (TPi _ _) = Nothing
domArg (TCoArr _ _ _) = Nothing
domArg (TCon _ _) = Nothing
domArg (TPro _ _ _ _) = Nothing
domArg (TTm _) = Nothing

-- | Codomain of an optional arrow type.
codEnd :: Maybe Ty -> Maybe Ty
codEnd Nothing = Nothing
codEnd (Just t) = codArg t

-- | See 'codEnd'.
codArg :: Ty -> Maybe Ty
codArg (TArr _ b) = Just b
codArg (TVar _) = Nothing
codArg (TAll _ _) = Nothing
codArg (TPi _ _) = Nothing
codArg (TCoArr _ _ _) = Nothing
codArg (TCon _ _) = Nothing
codArg (TPro _ _ _ _) = Nothing
codArg (TTm _) = Nothing

-- | Instantiation of an optional universal type.
instEnd :: Ty -> Maybe Ty -> Maybe Ty
instEnd _ Nothing = Nothing
instEnd t (Just u) = instArg t u

-- | See 'instEnd'.
instArg :: Ty -> Ty -> Maybe Ty
instArg t (TAll _ b) = Just (instTy b t)
instArg _ (TVar _) = Nothing
instArg _ (TArr _ _) = Nothing
instArg _ (TPi _ _) = Nothing
instArg _ (TCoArr _ _ _) = Nothing
instArg _ (TCon _ _) = Nothing
instArg _ (TPro _ _ _ _) = Nothing
instArg _ (TTm _) = Nothing

-- | Domain of an optional dependent function type.
piDomEnd :: Maybe Ty -> Maybe Ty
piDomEnd Nothing = Nothing
piDomEnd (Just t) = piDomArg t

-- | See 'piDomEnd'.
piDomArg :: Ty -> Maybe Ty
piDomArg (TPi a _) = Just a
piDomArg (TVar _) = Nothing
piDomArg (TArr _ _) = Nothing
piDomArg (TAll _ _) = Nothing
piDomArg (TCoArr _ _ _) = Nothing
piDomArg (TCon _ _) = Nothing
piDomArg (TPro _ _ _ _) = Nothing
piDomArg (TTm _) = Nothing

-- | Left endpoint of 'RCoInstR'.
instRLeftEnd :: RCo -> Expr -> Maybe Ty -> Maybe Ty
instRLeftEnd _ _ Nothing = Nothing
instRLeftEnd r e (Just t) = instRLeftArg r e t

-- | See 'instRLeftEnd'.
instRLeftArg :: RCo -> Expr -> Ty -> Maybe Ty
instRLeftArg r e (TPi _ b) = Just (instTm b (ECastR e (RCoSym (RCoPiDom r))))
instRLeftArg _ _ (TVar _) = Nothing
instRLeftArg _ _ (TArr _ _) = Nothing
instRLeftArg _ _ (TAll _ _) = Nothing
instRLeftArg _ _ (TCoArr _ _ _) = Nothing
instRLeftArg _ _ (TCon _ _) = Nothing
instRLeftArg _ _ (TPro _ _ _ _) = Nothing
instRLeftArg _ _ (TTm _) = Nothing

-- | Right endpoint of 'RCoInstR'.
instRRightEnd :: Expr -> Maybe Ty -> Maybe Ty
instRRightEnd _ Nothing = Nothing
instRRightEnd e (Just t) = instRRightArg e t

-- | See 'instRRightEnd'.
instRRightArg :: Expr -> Ty -> Maybe Ty
instRRightArg e (TPi _ b) = Just (instTm b e)
instRRightArg _ (TVar _) = Nothing
instRRightArg _ (TArr _ _) = Nothing
instRRightArg _ (TAll _ _) = Nothing
instRRightArg _ (TCoArr _ _ _) = Nothing
instRRightArg _ (TCon _ _) = Nothing
instRRightArg _ (TPro _ _ _ _) = Nothing
instRRightArg _ (TTm _) = Nothing

-- | Left endpoint of 'RCoCoInst'.
coInstLeftEnd :: RCo -> Co -> Maybe Ty -> Maybe Ty
coInstLeftEnd _ _ Nothing = Nothing
coInstLeftEnd r co (Just t) = coInstLeftArg r co t

-- | See 'coInstLeftEnd'.
coInstLeftArg :: RCo -> Co -> Ty -> Maybe Ty
coInstLeftArg r co (TCoArr _ _ b) =
    Just (instCo b (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r)))))
coInstLeftArg _ _ (TVar _) = Nothing
coInstLeftArg _ _ (TArr _ _) = Nothing
coInstLeftArg _ _ (TAll _ _) = Nothing
coInstLeftArg _ _ (TPi _ _) = Nothing
coInstLeftArg _ _ (TCon _ _) = Nothing
coInstLeftArg _ _ (TPro _ _ _ _) = Nothing
coInstLeftArg _ _ (TTm _) = Nothing

-- | Right endpoint of 'RCoCoInst'.
coInstRightEnd :: Co -> Maybe Ty -> Maybe Ty
coInstRightEnd _ Nothing = Nothing
coInstRightEnd co (Just t) = coInstRightArg co t

-- | See 'coInstRightEnd'.
coInstRightArg :: Co -> Ty -> Maybe Ty
coInstRightArg co (TCoArr _ _ b) = Just (instCo b co)
coInstRightArg _ (TVar _) = Nothing
coInstRightArg _ (TArr _ _) = Nothing
coInstRightArg _ (TAll _ _) = Nothing
coInstRightArg _ (TPi _ _) = Nothing
coInstRightArg _ (TCon _ _) = Nothing
coInstRightArg _ (TPro _ _ _ _) = Nothing
coInstRightArg _ (TTm _) = Nothing

-- | Left index endpoint of an optional 'TCoArr'.
coArrEndL :: Maybe Ty -> Maybe Ty
coArrEndL Nothing = Nothing
coArrEndL (Just t) = coArrArgL t

-- | See 'coArrEndL'.
coArrArgL :: Ty -> Maybe Ty
coArrArgL (TCoArr t1 _ _) = Just t1
coArrArgL (TVar _) = Nothing
coArrArgL (TArr _ _) = Nothing
coArrArgL (TAll _ _) = Nothing
coArrArgL (TPi _ _) = Nothing
coArrArgL (TCon _ _) = Nothing
coArrArgL (TPro _ _ _ _) = Nothing
coArrArgL (TTm _) = Nothing

-- | Right index endpoint of an optional 'TCoArr'.
coArrEndR :: Maybe Ty -> Maybe Ty
coArrEndR Nothing = Nothing
coArrEndR (Just t) = coArrArgR t

-- | See 'coArrEndR'.
coArrArgR :: Ty -> Maybe Ty
coArrArgR (TCoArr _ t2 _) = Just t2
coArrArgR (TVar _) = Nothing
coArrArgR (TArr _ _) = Nothing
coArrArgR (TAll _ _) = Nothing
coArrArgR (TPi _ _) = Nothing
coArrArgR (TCon _ _) = Nothing
coArrArgR (TPro _ _ _ _) = Nothing
coArrArgR (TTm _) = Nothing

-- | Domain type of an optional 'TAll' at 'KTy'.
allDomEnd :: Maybe Ty -> Maybe Ty
allDomEnd Nothing = Nothing
allDomEnd (Just t) = allDomArg t

-- | See 'allDomEnd'.
allDomArg :: Ty -> Maybe Ty
allDomArg (TAll (KTy a) _) = Just a
allDomArg (TAll KType _) = Nothing
allDomArg (TVar _) = Nothing
allDomArg (TArr _ _) = Nothing
allDomArg (TPi _ _) = Nothing
allDomArg (TCoArr _ _ _) = Nothing
allDomArg (TCon _ _) = Nothing
allDomArg (TPro _ _ _ _) = Nothing
allDomArg (TTm _) = Nothing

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
conEnd d (Just ts) = Just (TCon d ts)

-- | A promoted constructor applied to type arguments and field types, if they exist.
proEnd :: Nat -> Nat -> List Ty -> Maybe (List Ty) -> Maybe Ty
proEnd _ _ _ Nothing = Nothing
proEnd d i ts (Just fs) = Just (TPro d i ts fs)

-- | Argument @k@ of an application.
nthEnd :: Nat -> Maybe Ty -> Maybe Ty
nthEnd _ Nothing = Nothing
nthEnd k (Just t) = nthArg k t

-- | See 'nthEnd'.
nthArg :: Nat -> Ty -> Maybe Ty
nthArg k (TCon _ ts) = nthMay ts k
nthArg k (TPro _ _ _ fs) = nthMay fs k
nthArg _ (TVar _) = Nothing
nthArg _ (TArr _ _) = Nothing
nthArg _ (TAll _ _) = Nothing
nthArg _ (TPi _ _) = Nothing
nthArg _ (TCoArr _ _ _) = Nothing
nthArg _ (TTm _) = Nothing

{- | The left type of slot @k@ of constructor @j@ at the arguments of a
datatype type, the existential types @xs@ and the fields @es@: the slot
type at the parameters and the environment entries of the telescope
('envTys').
-}
fieldEnd :: Sig -> Nat -> Nat -> List Ty -> List Expr -> Maybe Ty -> Maybe Ty
fieldEnd _ _ _ _ _ Nothing = Nothing
fieldEnd sig j k xs es (Just t) = fieldArg sig j k xs es t

-- | See 'fieldEnd'.
fieldArg :: Sig -> Nat -> Nat -> List Ty -> List Expr -> Ty -> Maybe Ty
fieldArg sig j k xs es (TCon d ts) = paramsEnd (appendTys ts (envTysOf sig d j xs es)) (fieldOf sig d j k)
fieldArg _ _ _ _ _ (TVar _) = Nothing
fieldArg _ _ _ _ _ (TArr _ _) = Nothing
fieldArg _ _ _ _ _ (TAll _ _) = Nothing
fieldArg _ _ _ _ _ (TPi _ _) = Nothing
fieldArg _ _ _ _ _ (TCoArr _ _ _) = Nothing
fieldArg _ _ _ _ _ (TPro _ _ _ _) = Nothing
fieldArg _ _ _ _ _ (TTm _) = Nothing

{- | The environment entries of the telescope of constructor @j@ of
datatype @d@ at the existential types and the fields.
-}
envTysOf :: Sig -> Nat -> Nat -> List Ty -> List Expr -> List Ty
envTysOf [] _ _ _ _ = []
envTysOf (decl : _) Zero j xs es = envTysDecl decl j xs es
envTysOf (_ : sig) (Succ d) j xs es = envTysOf sig d j xs es

-- | See 'envTysOf'.
envTysDecl :: Decl -> Nat -> List Ty -> List Expr -> List Ty
envTysDecl (MkDecl _ cs) j xs es = envTysCons cs j xs es
envTysDecl (MkNewDecl _ _) _ _ _ = []

-- | See 'envTysOf'.
envTysCons :: List Con -> Nat -> List Ty -> List Expr -> List Ty
envTysCons [] _ _ _ = []
envTysCons (MkCon slots : _) Zero xs es = envTys slots xs es
envTysCons (_ : cs) (Succ j) xs es = envTysCons cs j xs es

{- | The type of slot @k@ of constructor @j@ of datatype @d@. See Note
[Constructor telescopes] in "DHCore.Dep.Sig".
-}
fieldOf :: Sig -> Nat -> Nat -> Nat -> Maybe Ty
fieldOf sig d j k = fieldAtCon (conOf sig d j) k

-- | See 'fieldOf'.
fieldAtCon :: Maybe Con -> Nat -> Maybe Ty
fieldAtCon Nothing _ = Nothing
fieldAtCon (Just con) k = nthMay (conSlots con) k

{- | The right type of slot @k@ of constructor @j@: the slot type at the
new parameters and at the forms of the pushed fields ('pushEsOrd').
-}
fieldEndR :: Sig -> Nat -> Nat -> Co -> List Ty -> List Co -> List Expr -> Maybe Ty -> Maybe Ty
fieldEndR _ _ _ _ _ _ _ Nothing = Nothing
fieldEndR sig j k co xs kos es (Just t) = fieldArgR sig j k co xs kos es t

-- | See 'fieldEndR'.
fieldArgR :: Sig -> Nat -> Nat -> Co -> List Ty -> List Co -> List Expr -> Ty -> Maybe Ty
fieldArgR sig j k co xs kos es (TCon d ts) = paramsEnd (appendTys ts (envTysROf sig d j co xs kos es)) (fieldOf sig d j k)
fieldArgR _ _ _ _ _ _ _ (TVar _) = Nothing
fieldArgR _ _ _ _ _ _ _ (TArr _ _) = Nothing
fieldArgR _ _ _ _ _ _ _ (TAll _ _) = Nothing
fieldArgR _ _ _ _ _ _ _ (TPi _ _) = Nothing
fieldArgR _ _ _ _ _ _ _ (TCoArr _ _ _) = Nothing
fieldArgR _ _ _ _ _ _ _ (TPro _ _ _ _) = Nothing
fieldArgR _ _ _ _ _ _ _ (TTm _) = Nothing

-- | The environment entries at the pushed fields. See 'envTysOf'.
envTysROf :: Sig -> Nat -> Nat -> Co -> List Ty -> List Co -> List Expr -> List Ty
envTysROf [] _ _ _ _ _ _ = []
envTysROf (decl : _) Zero j co xs kos es = envTysRDecl decl j co xs kos es
envTysROf (_ : sig) (Succ d) j co xs kos es = envTysROf sig d j co xs kos es

-- | See 'envTysROf'.
envTysRDecl :: Decl -> Nat -> Co -> List Ty -> List Co -> List Expr -> List Ty
envTysRDecl (MkDecl _ cs) j co xs kos es = envTysRCons cs Zero j co xs kos es
envTysRDecl (MkNewDecl _ _) _ _ _ _ _ = []

-- | See 'envTysROf'.
envTysRCons :: List Con -> Nat -> Nat -> Co -> List Ty -> List Co -> List Expr -> List Ty
envTysRCons [] _ _ _ _ _ _ = []
envTysRCons (MkCon slots : _) j Zero co xs kos es = envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
envTysRCons (_ : cs) j (Succ i) co xs kos es = envTysRCons cs (Succ j) i co xs kos es

-- | The right type of slot @k@ of constructor @j@ under a representational push.
fieldEndRR :: Sig -> Nat -> Nat -> RCo -> List Ty -> List Co -> List Expr -> Maybe Ty -> Maybe Ty
fieldEndRR _ _ _ _ _ _ _ Nothing = Nothing
fieldEndRR sig j k rco xs kos es (Just t) = fieldArgRR sig j k rco xs kos es t

-- | See 'fieldEndRR'.
fieldArgRR :: Sig -> Nat -> Nat -> RCo -> List Ty -> List Co -> List Expr -> Ty -> Maybe Ty
fieldArgRR sig j k rco xs kos es (TCon d ts) = paramsEnd (appendTys ts (envTysRROf sig d j rco xs kos es)) (fieldOf sig d j k)
fieldArgRR _ _ _ _ _ _ _ (TVar _) = Nothing
fieldArgRR _ _ _ _ _ _ _ (TArr _ _) = Nothing
fieldArgRR _ _ _ _ _ _ _ (TAll _ _) = Nothing
fieldArgRR _ _ _ _ _ _ _ (TPi _ _) = Nothing
fieldArgRR _ _ _ _ _ _ _ (TCoArr _ _ _) = Nothing
fieldArgRR _ _ _ _ _ _ _ (TPro _ _ _ _) = Nothing
fieldArgRR _ _ _ _ _ _ _ (TTm _) = Nothing

-- | The environment entries at the fields pushed through a representational cast.
envTysRROf :: Sig -> Nat -> Nat -> RCo -> List Ty -> List Co -> List Expr -> List Ty
envTysRROf [] _ _ _ _ _ _ = []
envTysRROf (decl : _) Zero j rco xs kos es = envTysRRDecl decl j rco xs kos es
envTysRROf (_ : sig) (Succ d) j rco xs kos es = envTysRROf sig d j rco xs kos es

-- | See 'envTysRROf'.
envTysRRDecl :: Decl -> Nat -> RCo -> List Ty -> List Co -> List Expr -> List Ty
envTysRRDecl (MkDecl _ cs) j rco xs kos es = envTysRRCons cs Zero j rco xs kos es
envTysRRDecl (MkNewDecl _ _) _ _ _ _ _ = []

-- | See 'envTysRROf'.
envTysRRCons :: List Con -> Nat -> Nat -> RCo -> List Ty -> List Co -> List Expr -> List Ty
envTysRRCons [] _ _ _ _ _ _ = []
envTysRRCons (MkCon slots : _) j Zero rco xs kos es = envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
envTysRRCons (_ : cs) j (Succ i) rco xs kos es = envTysRRCons cs (Succ j) i rco xs kos es

-- | Instantiate a field type, if it exists.
paramsEnd :: List Ty -> Maybe Ty -> Maybe Ty
paramsEnd _ Nothing = Nothing
paramsEnd ts (Just f) = Just (substParams ts f)
