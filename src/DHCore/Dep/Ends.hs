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
    fieldOf (..),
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
    fieldEnd (..),
    fieldArg (..),
    paramsEnd (..),
    consField (..),
    fieldAtCon (..),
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

{- | The type of slot @k@ of constructor @j@ of datatype @d@. See Note
[Constructor telescopes] in "DHCore.Dep.Sig".
-}
fieldOf :: Sig -> Nat -> Nat -> Nat -> Maybe Ty
fieldOf sig d j k = consField (nthMay sig d) j k

-- | See 'fieldOf'.
consField :: Maybe Decl -> Nat -> Nat -> Maybe Ty
consField Nothing _ _ = Nothing
consField (Just (MkDecl _ cs)) j k = fieldAtCon (nthMay cs j) k

-- | See 'fieldOf'.
fieldAtCon :: Maybe Con -> Nat -> Maybe Ty
fieldAtCon Nothing _ = Nothing
fieldAtCon (Just con) k = nthMay (conSlots con) k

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
coLeft sig (CoField j k xs co) = fieldEnd sig j k xs (coLeft sig co)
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
coRight sig (CoField j k xs co) = fieldEnd sig j k xs (coRight sig co)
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

{- | The type of slot @k@ of constructor @j@ at the arguments of a datatype
type and the existential types @xs@.
-}
fieldEnd :: Sig -> Nat -> Nat -> List Ty -> Maybe Ty -> Maybe Ty
fieldEnd _ _ _ _ Nothing = Nothing
fieldEnd sig j k xs (Just t) = fieldArg sig j k xs t

-- | See 'fieldEnd'.
fieldArg :: Sig -> Nat -> Nat -> List Ty -> Ty -> Maybe Ty
fieldArg sig j k xs (TCon d ts) = paramsEnd (appendTys ts xs) (fieldOf sig d j k)
fieldArg _ _ _ _ (TVar _) = Nothing
fieldArg _ _ _ _ (TArr _ _) = Nothing
fieldArg _ _ _ _ (TAll _ _) = Nothing
fieldArg _ _ _ _ (TPi _ _) = Nothing
fieldArg _ _ _ _ (TCoArr _ _ _) = Nothing
fieldArg _ _ _ _ (TPro _ _ _) = Nothing
fieldArg _ _ _ _ (TTm _) = Nothing

-- | A field type at the arguments of its datatype, if the field exists.
paramsEnd :: List Ty -> Maybe Ty -> Maybe Ty
paramsEnd _ Nothing = Nothing
paramsEnd ts (Just f) = Just (substParams ts f)
