{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Preservation for the second kernel: a step of "DHCore.Dep.Eval" keeps
the type of a closed expression. With 'DHCore.Dep.Eval.progress', this gives
type safety for closed index-disciplined Core in a well-formed signature.
-}
module DHCore.Dep.Preserve (
    preserve (..),
) where

import DHCore.Dep.Context
import DHCore.Dep.Eval (ReflectE (..), ReflectEs (..), Step (..))
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Meta (applyAlt, coClosed, reflectEq, reflectsEq)
import DHCore.Dep.Subst
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A retained copy of an erased expression.
type IsExpr :: Expr -> Type
data IsExpr e where
    IsExpr :: foreach (f :: Expr) -> IsExpr f

-- | The element at a position of a list of expressions, as a retained value.
lookupExpr :: foreach (xs :: List Expr) -> Lookup xs j x -> IsExpr x
lookupExpr (y : _) Here = IsExpr y
lookupExpr (_ : ys) (There l) = lookupExpr ys l
lookupExpr [] l = case l of {}

-- | @Plus n m k@: @n + m = k@.
type Plus :: Nat -> Nat -> Nat -> Type
data Plus n m k where
    PlusZ :: Plus Zero m m
    PlusS :: Plus n (Succ m) k -> Plus (Succ n) m k

-- | A successor on the second argument moves to the result.
plusSuccR :: Plus n m k -> Plus n (Succ m) (Succ k)
plusSuccR PlusZ = PlusZ
plusSuccR (PlusS p) = PlusS (plusSuccR p)

-- | Zero is a right unit, for the position of a lookup.
plusZeroR :: Lookup xs n x -> Plus n Zero n
plusZeroR Here = PlusZ
plusZeroR (There l) = PlusS (plusSuccR (plusZeroR l))

-- | The index form of an index term is the result of 'reflect'.
reflectEEq :: ReflectE e i -> i :~: reflect e
reflectEEq REVar = Refl
reflectEEq (RECon rs) = case reflectEsEq rs of
    Refl -> Refl

-- | 'reflectEEq' on each expression of a list.
reflectEsEq :: ReflectEs es is -> is :~: reflects es
reflectEsEq RENil = Refl
reflectEsEq (RECons r rs) = case reflectEEq r of
    Refl -> case reflectEsEq rs of
        Refl -> Refl

-- | The index fields of a constructor of an index datatype.
idxFieldsAt :: IdxCons sig cs -> Lookup cs j fs -> IdxFields sig fs
idxFieldsAt IdxConsNil lc = case lc of {}
idxFieldsAt (IdxConsCons fs _) Here = fs
idxFieldsAt (IdxConsCons _ ic) (There lc) = idxFieldsAt ic lc

-- | The alternative of constructor @i@ of an ordinary match.
altAt ::
    AltsOk sig g alts cs ts r ->
    Lookup cs i fs ->
    Lookup alts i alt ->
    HasType sig g alt (arrows (substParamsList ts fs) r)
altAt AltsNil lc _ = case lc of {}
altAt (AltsCons d _) Here Here = d
altAt (AltsCons _ ok) (There lc) (There la) = altAt ok lc la

{- | The alternative at position @n@ of a retained match whose alternatives
start at constructor @j0@: it is the alternative of constructor
@n + j0@.
-}
altRAt ::
    AltsROk sig g alts cs i d j0 r ->
    Lookup alts n alt ->
    Lookup cs n fs ->
    Plus n j0 j ->
    HasType sig g alt (altTy fs i d j r [])
altRAt AltsRNil la _ _ = case la of {}
altRAt (AltsRCons d _) Here Here PlusZ = d
altRAt (AltsRCons _ ok) (There la) (There lc) (PlusS p) = altRAt ok la lc p

-- | An application to the arguments of a function type with many arguments.
applyArgsTyping ::
    HasType sig g f (arrows ts r) ->
    ArgsOk sig g es ts ->
    HasType sig g (applyArgs f es) r
applyArgsTyping d ArgsNil = d
applyArgsTyping d (ArgsCons a as) = applyArgsTyping (TyApp d a) as

-- | Preservation: a step keeps the type of a closed expression.
preserve ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    Step e e' ->
    HasType sig [] e' a
preserve sig ws (EApp (ELam a body) e) (TyApp (TyLam _ db) de) SBeta =
    tySubst sig ws Zero [ETerm a] [] (TCon Zero []) e body (SZTerm (IsTy a) de) db
preserve _ _ (EApp (ELam _ _) _) (TyAppR df _) SBeta = case df of {}
preserve sig ws (EApp (ELamR (TCon d []) body) e) (TyAppR (TyLamR _ db) re) (SBetaR rs) =
    case reflectEq re of
        Refl -> case reflectEEq rs of
            Refl -> tySubst sig ws Zero [ERet (TCon d [])] [] (reflect e) e body (SZRet (IsTy (reflect e)) re) db
preserve _ _ (EApp (ELamR _ _) _) (TyApp df _) (SBetaR _) = case df of {}
preserve sig ws (EApp f _) (TyApp df de) (SAppL st) = TyApp (preserve sig ws f df st) de
preserve sig ws (EApp f _) (TyAppR df re) (SAppL st) = TyAppR (preserve sig ws f df st) re
preserve sig ws (ETApp (ETLam k body) t) (TyTApp (TyTLam _ db) kt) STBeta =
    tySubst sig ws Zero [EType k] [] t (EVar Zero) body (SZType (IsTy t) kt) db
preserve sig ws (ETApp e _) (TyTApp de kt) (STAppL st) = TyTApp (preserve sig ws e de st) kt
preserve sig ws (ECoApp (ECoLam t1 t2 body) _) (TyCoApp (TyCoLam _ _ db) dco) SCoBeta =
    tySubst sig ws Zero [ECoer t1 t2] [] (TCon Zero []) (EVar Zero) body (SZCoer (IsTy t1) (IsTy t2) dco) db
preserve sig ws (ECoApp f _) (TyCoApp df dco) (SCoAppL st) = TyCoApp (preserve sig ws f df st) dco
preserve _ _ (ECast _ _) (TyCast de dco _) SCast = case coClosed dco of
    Refl -> de
preserve _ _ (ECase (ECon _ _ _ _) _ _) (TyCase (TyCon l' lc _ args) l _ _ ok) (SCase la) =
    case lookupUnique l l' of
        Refl -> applyArgsTyping (altAt ok lc la) args
preserve sig ws (ECase e _ _) (TyCase de l ka kr ok) (SCaseScrut st) =
    TyCase (preserve sig ws e de st) l ka kr ok
preserve _ _ (ECaseR e r alts) (TyCaseR re idx l _ ok) st = caseRPreserve e r alts re idx l ok st
preserve sig ws (ELet a e b) (TyLet _ de db) SLet =
    tySubst sig ws Zero [ETerm a] [] (TCon Zero []) e b (SZTerm (IsTy a) de) db
preserve sig ws (EFix a e) (TyFix ka de) SFix = case substShiftTy Zero (TCon Zero []) a of
    Refl -> tySubst sig ws Zero [ETerm a] [] (TCon Zero []) (EFix a e) e (SZTerm (IsTy a) (TyFix ka de)) de
preserve _ _ (EVar _) _ st = case st of {}
preserve _ _ (ELam _ _) _ st = case st of {}
preserve _ _ (ELamR _ _) _ st = case st of {}
preserve _ _ (ETLam _ _) _ st = case st of {}
preserve _ _ (ECoLam _ _ _) _ st = case st of {}
preserve _ _ (ECon _ _ _ _) _ st = case st of {}

{- | Preservation for a retained match. The scrutinee of a closed retained
match is a constructor tree; the other forms of index terms are not closed.
-}
caseRPreserve ::
    forall sig i d cs e'.
    foreach (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    Reflect sig [] e i d ->
    IdxDecl sig d ->
    Lookup sig d (MkDecl [] cs) ->
    AltsROk sig [] alts cs i d Zero r ->
    Step (ECaseR e r alts) e' ->
    HasType sig [] e' r
caseRPreserve (ECon d j _ es) r alts (RCon l' lc rs) idx l ok (SCaseR la res) =
    case lookupUnique l l' of
        Refl -> case lookupExpr alts la of
            IsExpr alt -> case reflectsEq rs of
                Refl -> case reflectEsEq res of
                    Refl -> case substShiftTy Zero (TCon Zero []) r of
                        Refl ->
                            TyCoApp
                                ( applyAlt
                                    (idxFieldsAt (idxConsOf idx l) lc)
                                    alt
                                    (TPro d j (reflects es))
                                    d
                                    j
                                    r
                                    []
                                    (altRAt ok la lc (plusZeroR la))
                                    rs
                                    es
                                    Refl
                                )
                                CRefl
caseRPreserve (EVar _) _ _ (RVar l) _ _ _ _ = case l of {}
caseRPreserve (ELam _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (ELamR _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (EApp _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (ETLam _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (ETApp _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (ECoLam _ _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (ECoApp _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (ECast _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (ECase _ _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (ECaseR _ _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (ELet _ _ _) _ _ re _ _ _ _ = case re of {}
caseRPreserve (EFix _ _) _ _ re _ _ _ _ = case re of {}
