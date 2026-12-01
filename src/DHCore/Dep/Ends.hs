{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The types of a coercion, computed from its form. The step that pushes a
cast into a constructor uses them ('DHCore.Dep.Step.SPush'). They are in a
module of their own, because a constructor type of the step relation
mentions them, and GHC checks the datatypes of a module before it certifies
its functions.
-}
module DHCore.Dep.Ends (
    nthMay (..),
    conOf (..),
    fieldEnd (..),
    fieldEndR (..),
    coLeft (..),
    coRight (..),
    coLefts (..),
    coRights (..),
    consEnd (..),
    consJust (..),
    conEnd (..),
    proEnd (..),
    nthEnd (..),
    nthArg (..),
    pushKosOrd (..),
    pushEsOrd (..),
    fieldOf (..),
    envTysOf (..),
    envTysDecl (..),
    envTysCons (..),
    envTysROf (..),
    envTysRDecl (..),
    envTysRCons (..),
    consCon (..),
    fieldArg (..),
    fieldArgR (..),
    paramsEnd (..),
    callEnd (..),
) where

import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | The element at a position of a list, if the list is long enough.
nthMay :: List a -> Nat -> Maybe a
nthMay [] _ = Nothing
nthMay (x : _) Zero = Just x
nthMay (_ : xs) (Succ k) = nthMay xs k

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

-- | The fields of a pushed constructor, by its tags. See 'pushKosOrd'.
pushEsOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List Co -> List Expr -> List Co -> List Expr -> List Expr
pushEsOrd [] _ _ _ _ _ _ _ _ = []
pushEsOrd (TagTy : ord) j co xs k kos es kos0 es0 = pushEsOrd ord j co xs k kos es kos0 es0
pushEsOrd (TagCo : ord) j co xs k (_ : kos) es kos0 es0 = pushEsOrd ord j co xs (Succ (Succ k)) kos es kos0 es0
pushEsOrd (TagCo : ord) j co xs k [] es kos0 es0 = pushEsOrd ord j co xs (Succ (Succ k)) [] es kos0 es0
pushEsOrd (TagTm : ord) j co xs k kos (e : es) kos0 es0 = ECast e (CoField j k xs kos0 es0 co) : pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagTm : ord) j co xs k kos [] kos0 es0 = pushEsOrd ord j co xs (Succ k) kos [] kos0 es0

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
coLeft sig (CoPro d i kos) = proEnd d i (coLefts sig kos)
coLeft _ (CoStep e _) = Just (TTm e)
coLeft sig (CoNth k co) = nthEnd k (coLeft sig co)
coLeft sig (CoField j k xs _ es co) = fieldEnd sig j k xs es (coLeft sig co)
coLeft sig (CoCall f kos) = callEnd f (coLefts sig kos)

-- | See 'coLeft'.
coRight :: Sig -> Co -> Maybe Ty
coRight _ (CoVar _) = Nothing
coRight _ (CoRefl t) = Just t
coRight sig (CoSym co) = coLeft sig co
coRight sig (CoTrans _ c2) = coRight sig c2
coRight sig (CoCon d kos) = conEnd d (coRights sig kos)
coRight sig (CoPro d i kos) = proEnd d i (coRights sig kos)
coRight _ (CoStep _ e') = Just (reflect e')
coRight sig (CoNth k co) = nthEnd k (coRight sig co)
coRight sig (CoField j k xs kos es co) = fieldEndR sig j k co xs kos es (coRight sig co)
coRight sig (CoCall f kos) = callEnd f (coRights sig kos)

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

-- | A promoted constructor applied to types, if they exist.
proEnd :: Nat -> Nat -> Maybe (List Ty) -> Maybe Ty
proEnd _ _ Nothing = Nothing
proEnd d i (Just ts) = Just (TPro d i ts)

-- | Argument @k@ of an application.
nthEnd :: Nat -> Maybe Ty -> Maybe Ty
nthEnd _ Nothing = Nothing
nthEnd k (Just t) = nthArg k t

-- | See 'nthEnd'.
nthArg :: Nat -> Ty -> Maybe Ty
nthArg k (TCon _ ts) = nthMay ts k
nthArg k (TPro _ _ ts) = nthMay ts k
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
fieldArg _ _ _ _ _ (TPro _ _ _) = Nothing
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
fieldArgR _ _ _ _ _ _ _ (TPro _ _ _) = Nothing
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

-- | A field type at the arguments of its datatype, if the field exists.
paramsEnd :: List Ty -> Maybe Ty -> Maybe Ty
paramsEnd _ Nothing = Nothing
paramsEnd ts (Just f) = Just (substParams ts f)
