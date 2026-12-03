#!/usr/bin/env python3
"""Generate DHCore.Dep.Params: parameter-substitution commutation lemmas and
equivalence with iterated single-variable substitution over scoped syntax.
"""

from pathlib import Path
import importlib.util

# Reuse the single source of truth CTORS/SORTS/LISTS/TYPE from gen-dep-lemmas.py.
TYPE = {
    'N': 'Nat', 'Tags': 'List SlotTag', 'ExistsFlag': 'ExistsFlag',
    'K': 'Kind', 'Ty': 'Ty', 'Co': 'Co', 'RCo': 'RCo', 'RArg': 'RArg', 'E': 'Expr',
    'Tys': 'List Ty', 'Cos': 'List Co', 'RArgs': 'List RArg', 'Es': 'List Expr',
}
SORTS = {
    'Ty': ('shiftTy', 'substTy', 'TVar'),
    'Co': ('shiftCo', 'substCo', 'CoVar'),
    'E': ('shiftE', 'substE', 'EVar'),
}
NOVAR_SORTS = {
    'K': ('shiftKind', 'substKind'),
    'RCo': ('shiftRCo', 'substRCo'),
    'RArg': ('shiftRArg', 'substRArg'),
}
LISTS = {
    'Tys': ('Ty', 'shiftTys', 'substTys'),
    'Cos': ('Co', 'shiftCos', 'substCos'),
    'RArgs': ('RArg', 'shiftRArgs', 'substRArgs'),
    'Es': ('E', 'shiftEs', 'substEs'),
}
PFN = {
    'K': 'substParamsKindD', 'Ty': 'substParamsD', 'Tys': 'substParamsListD',
    'Co': 'substParamsCoD', 'Cos': 'substParamsCosD',
    'RCo': 'substParamsRCoD', 'RArg': 'substParamsRArgD', 'RArgs': 'substParamsRArgsD',
    'E': 'substParamsED', 'Es': 'substParamsEsD',
}
IFN = {
    'K': 'iterSubstKind', 'Ty': 'iterSubstTy', 'Tys': 'iterSubstTys',
    'Co': 'iterSubstCo', 'Cos': 'iterSubstCos',
    'RCo': 'iterSubstRCo', 'RArg': 'iterSubstRArg', 'RArgs': 'iterSubstRArgs',
    'E': 'iterSubstE', 'Es': 'iterSubstEs',
}
SPFX = {'K': 'SK', 'Ty': 'STy', 'Co': 'SCo', 'RCo': 'SRCo', 'RArg': 'SRArg', 'E': 'SE'}

STATIC_FIELDS = ('N', 'Tags', 'ExistsFlag')
CTORS = {
    'K': [('KType', []), ('KTy', [('Ty', 0)]), ('KFun', [('K', 0), ('K', 1)])],
    'Ty': [
        ('TArr', [('Ty', 0), ('Ty', 0)]), ('TAll', [('K', 0), ('Ty', 1)]), ('TExists', [('ExistsFlag', 0), ('K', 0), ('Ty', 1)]), ('TPi', [('Ty', 0), ('Ty', 1)]),
        ('TCoArr', [('Ty', 0), ('Ty', 0), ('Ty', 1)]), ('TCon', [('N', 0)]), ('TApp', [('Ty', 0), ('Ty', 0)]),
        ('TCast', [('Ty', 0), ('RCo', 0)]), ('TPro', [('N', 0), ('N', 0), ('Tys', 0), ('Tys', 0)]), ('TTm', [('E', 0)]),
    ],
    'Co': [
        ('CoRefl', [('Ty', 0)]), ('CoSym', [('Co', 0)]), ('CoTrans', [('Co', 0), ('Co', 0)]), ('CoCon', [('N', 0), ('Cos', 0)]),
        ('CoApp', [('Co', 0), ('Co', 0)]), ('CoAppL', [('Co', 0)]), ('CoAppR', [('Co', 0)]),
        ('CoPro', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0)]), ('CoStep', [('E', 0), ('E', 0)]), ('CoNth', [('N', 0), ('Co', 0)]),
        ('CoField', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0), ('Es', 0), ('Co', 0)]), ('CoCall', [('E', 0), ('Cos', 0)]),
        ('CoFieldR', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0), ('Es', 0), ('RCo', 0)]), ('CoCoArrL', [('RCo', 0)]), ('CoCoArrR', [('RCo', 0)]), ('CoAllDom', [('RCo', 0)]),
        ('CoArr', [('Co', 0), ('Co', 0)]), ('CoAll', [('K', 0), ('Co', 1)]), ('CoExists', [('ExistsFlag', 0), ('Co', 0)]), ('CoPi', [('Ty', 0), ('Co', 1)]),
        ('CoPiD', [('Co', 0), ('Co', 1)]), ('CoPiDom', [('Co', 0)]),
        ('CoDom', [('Co', 0)]), ('CoCod', [('Co', 0)]), ('CoInst', [('Co', 0), ('Ty', 0)]), ('CoGRefl', [('Ty', 0), ('Co', 0)]),
    ],
    'RCo': [
        ('RCoRefl', [('Ty', 0)]), ('RCoSym', [('RCo', 0)]), ('RCoTrans', [('RCo', 0), ('RCo', 0)]),
        ('RCoSub', [('Co', 0)]), ('RCoNew', [('N', 0), ('Tys', 0)]), ('RCoArr', [('RCo', 0), ('RCo', 0)]),
        ('RCoAll', [('K', 0), ('RCo', 1)]), ('RCoExists', [('ExistsFlag', 0), ('RCo', 0)]), ('RCoPi', [('Ty', 0), ('RCo', 1)]), ('RCoPiD', [('RCo', 0), ('RCo', 1)]), ('RCoCon', [('N', 0), ('RArgs', 0)]),
        ('RCoApp', [('RCo', 0), ('Co', 0)]), ('RCoDom', [('RCo', 0)]), ('RCoCod', [('RCo', 0)]),
        ('RCoInst', [('RCo', 0), ('Ty', 0)]), ('RCoInstK', [('RCo', 0), ('Ty', 0)]), ('RCoInstArr', [('RCo', 0), ('Ty', 0)]),
        ('RCoPiDom', [('RCo', 0)]), ('RCoInstR', [('RCo', 0), ('E', 0)]), ('RCoCoInst', [('RCo', 0), ('Co', 0)]),
        ('RCoField', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0), ('Es', 0), ('RCo', 0)]),
    ],
    'RArg': [('RANom', [('Co', 0)]), ('RARep', [('RCo', 0)]), ('RAPhant', [('Ty', 0), ('Ty', 0)])],
    'E': [
        ('ELam', [('Ty', 0), ('E', 1)]), ('ELamR', [('Ty', 0), ('E', 1)]), ('EApp', [('E', 0), ('E', 0)]), ('ETLam', [('K', 0), ('E', 1)]),
        ('ETApp', [('E', 0), ('Ty', 0)]), ('ECoLam', [('Ty', 0), ('Ty', 0), ('E', 1)]), ('EPack', [('Ty', 0), ('Ty', 0), ('E', 0)]), ('ECoApp', [('E', 0), ('Co', 0)]),
        ('ECast', [('E', 0), ('Co', 0)]), ('ECastR', [('E', 0), ('RCo', 0)]),
        ('ECon', [('N', 0), ('N', 0), ('Tys', 0), ('Tags', 0), ('Tys', 0), ('Cos', 0), ('Es', 0)]),
        ('ECase', [('E', 0), ('Ty', 0), ('Es', 0)]),
        ('ECaseR', [('Ty', 0), ('E', 0), ('Co', 0), ('Ty', 0), ('Es', 0)]),
        ('ELet', [('Ty', 0), ('E', 0), ('E', 1)]), ('EFix', [('Ty', 0), ('E', 1)]),
        ('ETy', [('Ty', 0)]), ('EAbsurd', [('Ty', 0), ('Co', 0)]),
    ],
}
ALL = ['K', 'Ty', 'Tys', 'Co', 'Cos', 'RCo', 'RArg', 'RArgs', 'E', 'Es']

def shfn(s):
    if s in SORTS: return SORTS[s][0]
    if s in NOVAR_SORTS: return NOVAR_SORTS[s][0]
    return LISTS[s][1]

def sufn(s):
    if s in SORTS: return SORTS[s][1]
    if s in NOVAR_SORTS: return NOVAR_SORTS[s][1]
    return LISTS[s][2]

def nest(calls):
    if not calls:
        return "Refl"
    lines = []
    for i, call in enumerate(calls):
        ind = "    " * (i + 1)
        if i == 0:
            lines.append(f"case {call} of")
        else:
            lines.append(f"{'    ' * i}Refl -> case {call} of")
    lines.append(f"{'    ' * len(calls)}Refl -> Refl")
    return "\n".join(lines)

PRELUDE = r"""{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Commutation lemmas for parameter substitution ('substParamsD') across
all syntax categories, and equivalence with iterated single-variable
substitution ('iterSubstTy') on scoped syntax ('DHCore.Dep.Scoped').

scripts/gen-dep-params.py generates this module from the table of
constructors.
-}
module DHCore.Dep.Params (
    shiftCohRepl (..),
    shiftUR (..),
    shiftUnreflect (..),
    shiftUnreflects (..),
    substUnreflect (..),
    substUnreflects (..),
    shiftNthTy (..),
    substNthTy (..),
    shiftParamsKindU (..),
    shiftParamsU (..),
    shiftParamsListU (..),
    substParamsKindU (..),
    substParamsU (..),
    substParamsListU (..),
    substParamsInstDK (..),
    InsertList (..),
    insertListShift (..),
    insertNthTy (..),
    substParamsShiftKind (..),
    substParamsShiftTy (..),
    substParamsShiftTys (..),
    substParamsKindComp (..),
    substParamsComp (..),
    substParamsListComp (..),
    lenTys (..),
    AllCanon (..),
    substParamsEqIterKind (..),
    substParamsEqIterTy (..),
    shiftReplNCoh (..),
    addNatZeroR (..),
    addNatSuccR (..),
) where

import DHCore.Arith
import DHCore.Dep.Lemmas
import DHCore.Dep.Scoped
import DHCore.Dep.Syntax
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Right unit of 'addNat'.
addNatZeroR :: foreach (d :: Nat) -> addNat d Zero :~: d
addNatZeroR Zero = Refl
addNatZeroR (Succ d) = case addNatZeroR d of
    Refl -> Refl

-- | Right successor law for 'addNat'.
addNatSuccR :: foreach (d :: Nat) (n :: Nat) -> addNat d (Succ n) :~: Succ (addNat d n)
addNatSuccR Zero _ = Refl
addNatSuccR (Succ d) n = case addNatSuccR d n of
    Refl -> Refl

-- | Length of a list of types.
lenTys :: List Ty -> Nat
lenTys [] = Zero
lenTys (_ : ts) = Succ (lenTys ts)

-- | Shifting preserves 'tagsTmTys'.
tagsTmTysShift :: foreach (c :: Nat) (ts :: List Ty) -> tagsTmTys (shiftTys c ts) :~: tagsTmTys ts
tagsTmTysShift _ [] = Refl
tagsTmTysShift c (_ : ts) = case tagsTmTysShift c ts of
    Refl -> Refl

-- | Substitution preserves 'tagsTmTys'.
tagsTmTysSubst :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) -> tagsTmTys (substTys c s ts) :~: tagsTmTys ts
tagsTmTysSubst _ _ [] = Refl
tagsTmTysSubst c s (_ : ts) = case tagsTmTysSubst c s ts of
    Refl -> Refl

-- | Parameter substitution preserves 'tagsTmTys'.
tagsTmTysSubstParamsD :: foreach (d :: Nat) (ts :: List Ty) (fs :: List Ty) -> tagsTmTys (substParamsListD d ts fs) :~: tagsTmTys fs
tagsTmTysSubstParamsD _ _ [] = Refl
tagsTmTysSubstParamsD d ts (_ : fs) = case tagsTmTysSubstParamsD d ts fs of
    Refl -> Refl

-- | A shift moves into 'reflect' (helper for 'shiftCohRepl').
shiftReflectLocal :: foreach (c :: Nat) (e :: Expr) -> shiftTy c (reflect e) :~: reflect (shiftE c e)
shiftReflectLocal _ (EVar _) = Refl
shiftReflectLocal c (ECon d i ts ord xs kos es) = shiftReflectConLocal c d i ts ord xs kos es
shiftReflectLocal _ (ELam _ _) = Refl
shiftReflectLocal _ (ELamR _ _) = Refl
shiftReflectLocal _ (EApp _ _) = Refl
shiftReflectLocal _ (ETLam _ _) = Refl
shiftReflectLocal _ (ETApp _ _) = Refl
shiftReflectLocal _ (ECoLam _ _ _) = Refl
shiftReflectLocal _ (EPack _ _ _) = Refl
shiftReflectLocal _ (ECoApp _ _) = Refl
shiftReflectLocal _ (ECast _ _) = Refl
shiftReflectLocal _ (ECastR _ _) = Refl
shiftReflectLocal _ (ECase _ _ _) = Refl
shiftReflectLocal _ (ECaseR _ _ _ _ _) = Refl
shiftReflectLocal _ (ELet _ _ _) = Refl
shiftReflectLocal _ (EFix _ _) = Refl
shiftReflectLocal _ (ETy _) = Refl
shiftReflectLocal _ (EAbsurd _ _) = Refl

allTagTmLenShiftLocal :: foreach (c :: Nat) (ord :: List SlotTag) (es :: List Expr) -> allTagTmLen ord (shiftEs c es) :~: allTagTmLen ord es
allTagTmLenShiftLocal _ [] [] = Refl
allTagTmLenShiftLocal _ [] (_ : _) = Refl
allTagTmLenShiftLocal _ (TagTy : _) _ = Refl
allTagTmLenShiftLocal _ (TagTyK : _) _ = Refl
allTagTmLenShiftLocal _ (TagTyArr : _) _ = Refl
allTagTmLenShiftLocal _ (TagCo : _) _ = Refl
allTagTmLenShiftLocal _ (TagRet : _) _ = Refl
allTagTmLenShiftLocal _ (TagTm : _) [] = Refl
allTagTmLenShiftLocal c (TagTm : ord) (_ : es) = allTagTmLenShiftLocal c ord es

shiftReflectsLocal :: foreach (c :: Nat) (es :: List Expr) -> shiftTys c (reflects es) :~: reflects (shiftEs c es)
shiftReflectsLocal _ [] = Refl
shiftReflectsLocal c (e : es) = case shiftReflectLocal c e of
    Refl -> case shiftReflectsLocal c es of
        Refl -> Refl

shiftReflectConFlagLocal ::
    foreach (c :: Nat) (b :: Bool) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (es :: List Expr) ->
    shiftTy c (reflectConFlag b d i ts ord es) :~: reflectConFlag b d i (shiftTys c ts) ord (shiftEs c es)
shiftReflectConFlagLocal c True _ _ _ _ es = case shiftReflectsLocal c es of
    Refl -> Refl
shiftReflectConFlagLocal _ False _ _ _ _ _ = Refl

shiftReflectConLocal ::
    foreach (c :: Nat) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    shiftTy c (reflectCon d i ts ord xs kos es) :~: reflectCon d i (shiftTys c ts) ord (shiftTys c xs) (shiftCos c kos) (shiftEs c es)
shiftReflectConLocal c d i ts ord [] [] es = case allTagTmLenShiftLocal c ord es of
    Refl -> shiftReflectConFlagLocal c (allTagTmLen ord es) d i ts ord es
shiftReflectConLocal _ _ _ _ _ (_ : _) _ _ = Refl
shiftReflectConLocal _ _ _ _ _ [] (_ : _) _ = Refl

-- | Shifting a coherent replacement keeps it coherent.
shiftCohRepl ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    shiftRepl c (cohRepl k0 e0) :~: cohRepl (shiftCo c k0) (shiftE c e0)
shiftCohRepl c _ e0 = case shiftReflectLocal c e0 of
    Refl -> Refl

-- | Iterated shifting of a coherent replacement keeps it coherent.
shiftReplNCoh ::
    foreach (n :: Nat) (k0 :: Co) (e0 :: Expr) ->
    shiftReplN n (cohRepl k0 e0) :~: cohRepl (shiftCoN n k0) (shiftEN n e0)
shiftReplNCoh Zero _ _ = Refl
shiftReplNCoh (Succ n) k0 e0 = case shiftReplNCoh n k0 e0 of
    Refl -> shiftCohRepl Zero (shiftCoN n k0) (shiftEN n e0)

-- | A shift moves into the canonical expression of a type.
shiftUnreflect :: foreach (c :: Nat) (t :: Ty) -> shiftE c (unreflect t) :~: unreflect (shiftTy c t)
shiftUnreflect _ (TVar _) = Refl
shiftUnreflect _ (TArr _ _) = Refl
shiftUnreflect _ (TAll _ _) = Refl
shiftUnreflect _ (TExists _ _ _) = Refl
shiftUnreflect _ (TPi _ _) = Refl
shiftUnreflect _ (TCoArr _ _ _) = Refl
shiftUnreflect _ (TCon _) = Refl
shiftUnreflect _ (TApp _ _) = Refl
shiftUnreflect _ (TCast _ _) = Refl
shiftUnreflect c (TPro _ _ _ fs) = case tagsTmTysShift c fs of
    Refl -> case shiftUnreflects c fs of
        Refl -> Refl
shiftUnreflect _ (TTm _) = Refl

-- | 'shiftUnreflect' on a list of types.
shiftUnreflects :: foreach (c :: Nat) (ts :: List Ty) -> shiftEs c (unreflects ts) :~: unreflects (shiftTys c ts)
shiftUnreflects _ [] = Refl
shiftUnreflects c (t : ts) = case shiftUnreflect c t of
    Refl -> case shiftUnreflects c ts of
        Refl -> Refl

-- | Shifting preserves canonical unreflection.
shiftUR ::
    foreach (c :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    unreflect (reflect (shiftE c e0)) :~: shiftE c e0
shiftUR c e0 ur = case shiftReflectLocal c e0 of
    Refl -> case shiftUnreflect c (reflect e0) of
        Refl -> case ur of
            Refl -> Refl

-- | Variable case of 'substUnreflect'.
unreflectVar ::
    foreach (k0 :: Co) (e0 :: Expr) (m :: Maybe Nat) ->
    unreflect (reflect e0) :~: e0 ->
    substEVar (cohRepl k0 e0) m :~: unreflect (substVar (cohRepl k0 e0) m)
unreflectVar _ _ (Just _) _ = Refl
unreflectVar _ _ Nothing ur = case ur of
    Refl -> Refl

-- | A coherent substitution moves into the canonical expression of a type.
substUnreflect ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (t :: Ty) ->
    unreflect (reflect e0) :~: e0 ->
    substE c (cohRepl k0 e0) (unreflect t) :~: unreflect (substTy c (cohRepl k0 e0) t)
substUnreflect c k0 e0 (TVar x) ur = unreflectVar k0 e0 (thick c x) ur
substUnreflect _ _ _ (TArr _ _) _ = Refl
substUnreflect _ _ _ (TAll _ _) _ = Refl
substUnreflect _ _ _ (TExists _ _ _) _ = Refl
substUnreflect _ _ _ (TPi _ _) _ = Refl
substUnreflect _ _ _ (TCoArr _ _ _) _ = Refl
substUnreflect _ _ _ (TCon _) _ = Refl
substUnreflect _ _ _ (TApp _ _) _ = Refl
substUnreflect _ _ _ (TCast _ _) _ = Refl
substUnreflect c k0 e0 (TPro _ _ _ fs) ur = case tagsTmTysSubst c (cohRepl k0 e0) fs of
    Refl -> case substUnreflects c k0 e0 fs ur of
        Refl -> Refl
substUnreflect _ _ _ (TTm _) _ = Refl

-- | 'substUnreflect' on a list of types.
substUnreflects ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (ts :: List Ty) ->
    unreflect (reflect e0) :~: e0 ->
    substEs c (cohRepl k0 e0) (unreflects ts) :~: unreflects (substTys c (cohRepl k0 e0) ts)
substUnreflects _ _ _ [] _ = Refl
substUnreflects c k0 e0 (t : ts) ur = case substUnreflect c k0 e0 t ur of
    Refl -> case substUnreflects c k0 e0 ts ur of
        Refl -> Refl

-- | A shift moves into 'nthTy'.
shiftNthTy :: foreach (c :: Nat) (ts :: List Ty) (x :: Nat) -> shiftTy c (nthTy ts x) :~: nthTy (shiftTys c ts) x
shiftNthTy _ [] _ = Refl
shiftNthTy _ (_ : _) Zero = Refl
shiftNthTy c (_ : ts) (Succ x) = shiftNthTy c ts x

-- | A substitution moves into 'nthTy'.
substNthTy :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) (x :: Nat) -> substTy c s (nthTy ts x) :~: nthTy (substTys c s ts) x
substNthTy _ _ [] _ = Refl
substNthTy _ _ (_ : _) Zero = Refl
substNthTy c s (_ : ts) (Succ x) = substNthTy c s ts x

-- | Shifting above @d@ preserves 'coVarBelow'.
shiftCoVarBelow :: foreach (d :: Nat) (c :: Nat) (x :: Nat) -> shiftCo (addNat d c) (coVarBelow d x) :~: coVarBelow d x
shiftCoVarBelow Zero _ _ = Refl
shiftCoVarBelow (Succ _) _ Zero = Refl
shiftCoVarBelow (Succ d) c (Succ x) = shiftCoVarBelowStep d c x (ltNat x d) Refl

shiftCoVarBelowStep ::
    foreach (d :: Nat) (c :: Nat) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    shiftCo (Succ (addNat d c)) (coVarBelowFlag b (Succ x)) :~: coVarBelowFlag b (Succ x)
shiftCoVarBelowStep d c x True eq = case ltNatToLT x d eq of
    lt -> case shiftVarLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of
        Refl -> Refl
shiftCoVarBelowStep _ _ _ False _ = Refl

-- | Extract 'LTNat' from @ltNat x d :~: True@.
ltNatToLT :: foreach (x :: Nat) (d :: Nat) -> ltNat x d :~: True -> LTNat x d
ltNatToLT _ Zero eq = case eq of {}
ltNatToLT Zero (Succ _) Refl = ltZeroSucc
ltNatToLT (Succ x) (Succ d) eq = LESucc (ltNatToLT x d eq)

-- | @d <= addNat d c@.
leAddNat :: foreach (d :: Nat) (c :: Nat) -> LE d (addNat d c)
leAddNat Zero _ = LEZero
leAddNat (Succ d) c = LESucc (leAddNat d c)

-- | Substituting above @d@ preserves 'coVarBelow'.
substCoVarBelow :: foreach (d :: Nat) (c :: Nat) (s :: Repl) (x :: Nat) -> substCo (addNat d c) s (coVarBelow d x) :~: coVarBelow d x
substCoVarBelow Zero _ _ _ = Refl
substCoVarBelow (Succ _) _ _ Zero = Refl
substCoVarBelow (Succ d) c s (Succ x) = substCoVarBelowStep d c s x (ltNat x d) Refl

substCoVarBelowStep ::
    foreach (d :: Nat) (c :: Nat) (s :: Repl) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    substCo (Succ (addNat d c)) s (coVarBelowFlag b (Succ x)) :~: coVarBelowFlag b (Succ x)
substCoVarBelowStep d c _ x True eq = case ltNatToLT x d eq of
    lt -> case thickLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of
        Refl -> Refl
substCoVarBelowStep _ _ _ _ False _ = Refl

-- | Substituting closed reflexive junk at @d@ decrements 'coVarBelow' from @Succ d@ to @d@.
substCoVarBelowDec ::
    foreach (d :: Nat) (e0 :: Expr) (x :: Nat) ->
    substCo d (cohRepl (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) e0) (coVarBelow (Succ d) x) :~: coVarBelow d x
substCoVarBelowDec Zero _ Zero = Refl
substCoVarBelowDec Zero _ (Succ _) = Refl
substCoVarBelowDec (Succ _) _ Zero = Refl
substCoVarBelowDec (Succ d) e0 (Succ x) = substCoVarBelowDecStep d e0 x (ltNat x d) (ltNat x (Succ d)) Refl Refl

substCoVarBelowDecStep ::
    foreach (d :: Nat) (e0 :: Expr) (x :: Nat) (b1 :: Bool) (b2 :: Bool) ->
    ltNat x d :~: b1 ->
    ltNat x (Succ d) :~: b2 ->
    substCo (Succ d) (cohRepl (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) e0) (coVarBelowFlag b2 (Succ x))
        :~: coVarBelowFlag b1 (Succ x)
substCoVarBelowDecStep d _ x True True eq1 _ = case ltNatToLT x d eq1 of
    lt -> case thickLt d x lt of
        Refl -> Refl
substCoVarBelowDecStep d _ x False True eq1 eq2 = case ltNatEq d x eq1 eq2 of
    Refl -> case thickEq x of
        Refl -> Refl
substCoVarBelowDecStep _ _ _ False False _ _ = Refl
substCoVarBelowDecStep d _ x True False eq1 eq2 = case ltNatTrue x (Succ d) (ltSuccR (ltNatToLT x d eq1)) of
    eqT -> case eqT of
        Refl -> case eq2 of {}

-- | @x < d@ implies @ltNat x d = True@.
ltNatTrue :: foreach (x :: Nat) (d :: Nat) -> LTNat x d -> ltNat x d :~: True
ltNatTrue _ Zero lt = case lt of {}
ltNatTrue Zero (Succ _) _ = Refl
ltNatTrue (Succ x) (Succ d) lt = ltNatTrue x d (invLTSucc lt)

-- | @not (x < d)@ and @x < Succ d@ imply @x = d@.
ltNatEq :: foreach (d :: Nat) (x :: Nat) -> ltNat x d :~: False -> ltNat x (Succ d) :~: True -> x :~: d
ltNatEq Zero Zero _ _ = Refl
ltNatEq Zero (Succ _) _ eq2 = case eq2 of {}
ltNatEq (Succ _) Zero eq1 _ = case eq1 of {}
ltNatEq (Succ d) (Succ x) eq1 eq2 = case ltNatEq d x eq1 eq2 of
    Refl -> Refl

-- | Shifting an index above @d@ does not affect 'coVarBelow'.
coVarBelowShift :: foreach (d :: Nat) (c :: Nat) (x :: Nat) -> coVarBelow d (shiftVar (addNat d c) x) :~: coVarBelow d x
coVarBelowShift Zero _ _ = Refl
coVarBelowShift (Succ _) _ Zero = Refl
coVarBelowShift (Succ d) c (Succ x) = coVarBelowShiftStep d c x (ltNat x d) Refl

coVarBelowShiftStep ::
    foreach (d :: Nat) (c :: Nat) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    coVarBelowFlag (ltNat (shiftVar (addNat d c) x) d) (Succ (shiftVar (addNat d c) x)) :~: coVarBelowFlag b (Succ x)
coVarBelowShiftStep d c x True eq = case ltNatToLT x d eq of
    lt -> case shiftVarLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of
        Refl -> case eq of
            Refl -> Refl
coVarBelowShiftStep d c x False eq = case dich (addNat d c) x of
    DichGt lt -> case shiftVarLt (addNat d c) x lt of
        Refl -> case eq of
            Refl -> Refl
    DichLe ge -> case shiftVarGe (addNat d c) x ge of
        Refl -> case ltNatGeFalse (Succ x) d (leSuccR (leTrans (leAddNat d c) ge)) of
            Refl -> Refl

-- | @d <= x@ implies @ltNat x d = False@.
ltNatGeFalse :: foreach (x :: Nat) (d :: Nat) -> LE d x -> ltNat x d :~: False
ltNatGeFalse _ Zero _ = Refl
ltNatGeFalse Zero (Succ _) le = case le of {}
ltNatGeFalse (Succ x) (Succ d) (LESucc le) = ltNatGeFalse x d le

-- | Shifting at @c <= d@ commutes with 'coVarBelow' while incrementing @d@.
shiftCoVarBelowLe ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (x :: Nat) ->
    shiftCo c (coVarBelow d x) :~: coVarBelow (Succ d) (shiftVar c x)
shiftCoVarBelowLe Zero d _ x = shiftCoVarBelowZero d x (ltNat x d) Refl
shiftCoVarBelowLe (Succ _) Zero le _ = case le of {}
shiftCoVarBelowLe (Succ _) (Succ _) _ Zero = Refl
shiftCoVarBelowLe (Succ c) (Succ d) (LESucc le) (Succ x) =
    shiftCoVarBelowLeStep c d le x (ltNat x d) Refl

shiftCoVarBelowZero ::
    foreach (d :: Nat) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    shiftCo Zero (coVarBelowFlag b x) :~: coVarBelowFlag b (Succ x)
shiftCoVarBelowZero _ _ True _ = Refl
shiftCoVarBelowZero _ _ False _ = Refl

shiftCoVarBelowLeStep ::
    foreach (c :: Nat) (d :: Nat) ->
    LE c d ->
    foreach (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    shiftCo (Succ c) (coVarBelowFlag b (Succ x)) :~: coVarBelowFlag (ltNat (shiftVar c x) (Succ d)) (Succ (shiftVar c x))
shiftCoVarBelowLeStep c d le x True eq = case ltNatToLT x d eq of
    lt -> case shiftVarLtBound c d le x lt of
        lt' -> case ltNatTrue (shiftVar c x) (Succ d) lt' of
            Refl -> Refl
shiftCoVarBelowLeStep c d le x False eq = case dich c x of
    DichGt lt -> case shiftVarLt c x lt of
        Refl -> case ltNatTrue x d (ltLeTrans lt le) of
            eqT -> case eqT of
                Refl -> case eq of {}
    DichLe ge -> case shiftVarGe c x ge of
        Refl -> case eq of
            Refl -> Refl

shiftVarLtBound :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (x :: Nat) -> LTNat x d -> LTNat (shiftVar c x) (Succ d)
shiftVarLtBound c _ _ x lt = case dich c x of
    DichGt ltc -> case shiftVarLt c x ltc of
        Refl -> ltSuccR lt
    DichLe ge -> case shiftVarGe c x ge of
        Refl -> LESucc lt

-- | 'substParamsCoD' is idempotent on 'coVarBelow'.
coVarBelowIdem :: foreach (d :: Nat) (ts :: List Ty) (x :: Nat) -> substParamsCoD d ts (coVarBelow d x) :~: coVarBelow d x
coVarBelowIdem d ts x = coVarBelowIdemStep d ts x (ltNat x d) Refl

coVarBelowIdemStep ::
    foreach (d :: Nat) (ts :: List Ty) (x :: Nat) (b :: Bool) ->
    ltNat x d :~: b ->
    substParamsCoD d ts (coVarBelowFlag b x) :~: coVarBelowFlag b x
coVarBelowIdemStep d _ x True eq = case eq of
    Refl -> Refl
coVarBelowIdemStep _ _ _ False _ = Refl

-- | Insertion of one type @u@ at position @c@ in a parameter list.
type InsertList :: Nat -> Ty -> List Ty -> List Ty -> Type
data InsertList c u ts ts' where
    InsLZ :: InsertList Zero u ts (u : ts)
    InsLS :: InsertList c u ts ts' -> InsertList (Succ c) u (t : ts) (t : ts')

-- | Shifting preserves 'InsertList'.
insertListShift ::
    foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) ->
    InsertList c u ts ts' ->
    InsertList c (shiftTy Zero u) (shiftTys Zero ts) (shiftTys Zero ts')
insertListShift Zero _ _ _ InsLZ = InsLZ
insertListShift (Succ c) u (_ : ts) (_ : ts') (InsLS ins) = InsLS (insertListShift c u ts ts' ins)

-- | Looking up a shifted index in an inserted list returns the original entry.
insertNthTy ::
    foreach (c :: Nat) (ts :: List Ty) (ts' :: List Ty) (x :: Nat) ->
    InsertList c u ts ts' ->
    nthTy ts' (shiftVar c x) :~: nthTy ts x
insertNthTy Zero _ _ _ InsLZ = Refl
insertNthTy (Succ _) (_ : _) (_ : _) Zero (InsLS _) = Refl
insertNthTy (Succ c) (_ : ts) (_ : ts') (Succ x) (InsLS ins) = insertNthTy c ts ts' x ins

-- | Retained copy of a type list.
type IsList :: List Ty -> Type
data IsList ts where
    IsList :: foreach (ts :: List Ty) -> IsList ts

-- | Extension of a parameter list by shifting at @c@ and inserting @TVar c@.
type ShiftIns :: Nat -> List Ty -> List Ty -> Type
data ShiftIns c ts ts' where
    SIZ :: ShiftIns Zero ts (TVar Zero : shiftTys Zero ts)
    SIS ::
        IsList ts ->
        IsList ts' ->
        ShiftIns c ts ts' ->
        ShiftIns (Succ c) (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero ts')

-- | Lookup law for 'ShiftIns'.
shiftInsNth ::
    foreach (c :: Nat) (ts :: List Ty) (ts' :: List Ty) (x :: Nat) ->
    ShiftIns c ts ts' ->
    nthTy ts' (shiftVar c x) :~: shiftTy c (nthTy ts x)
shiftInsNth Zero ts _ x SIZ = case shiftNthTy Zero ts x of
    Refl -> Refl
shiftInsNth (Succ _) _ _ Zero (SIS _ _ _) = Refl
shiftInsNth (Succ c) _ _ (Succ x) (SIS (IsList ts) (IsList ts') si) =
    case shiftNthTy Zero ts' (shiftVar c x) of
        Refl -> case shiftInsNth c ts ts' x si of
            Refl -> case shiftNthTy Zero ts x of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) (nthTy ts x) of
                    Refl -> Refl

-- | 'substParamsD' distributes over 'nthTy'.
substParamsNthD ::
    foreach (d :: Nat) (ts :: List Ty) (us :: List Ty) (x :: Nat) ->
    substParamsD d ts (nthTy us x) :~: nthTy (substParamsListD d ts us) x
substParamsNthD _ _ [] _ = Refl
substParamsNthD _ _ (_ : _) Zero = Refl
substParamsNthD d ts (_ : us) (Succ x) = substParamsNthD d ts us x

-- | 'substParamsED' commutes with 'unreflect'.
substParamsUnreflectD ::
    foreach (d :: Nat) (ts :: List Ty) (u :: Ty) ->
    substParamsED d ts (unreflect u) :~: unreflect (substParamsD d ts u)
substParamsUnreflectD _ _ (TVar _) = Refl
substParamsUnreflectD _ _ (TArr _ _) = Refl
substParamsUnreflectD _ _ (TAll _ _) = Refl
substParamsUnreflectD _ _ (TExists _ _ _) = Refl
substParamsUnreflectD _ _ (TPi _ _) = Refl
substParamsUnreflectD _ _ (TCoArr _ _ _) = Refl
substParamsUnreflectD _ _ (TCon _) = Refl
substParamsUnreflectD _ _ (TApp _ _) = Refl
substParamsUnreflectD _ _ (TCast _ _) = Refl
substParamsUnreflectD d ts (TPro _ _ _ fs) = case tagsTmTysSubstParamsD d ts fs of
    Refl -> case substParamsUnreflectsD d ts fs of
        Refl -> Refl
substParamsUnreflectD _ _ (TTm _) = Refl

substParamsUnreflectsD ::
    foreach (d :: Nat) (ts :: List Ty) (fs :: List Ty) ->
    substParamsEsD d ts (unreflects fs) :~: unreflects (substParamsListD d ts fs)
substParamsUnreflectsD _ _ [] = Refl
substParamsUnreflectsD d ts (f : fs) = case substParamsUnreflectD d ts f of
    Refl -> case substParamsUnreflectsD d ts fs of
        Refl -> Refl

-- | Every type in a parameter list is canonical (@reflect (unreflect t) = t@).
type AllCanon :: List Ty -> Type
data AllCanon ts where
    ACNil :: AllCanon []
    ACCons :: reflect (unreflect t) :~: t -> AllCanon ts -> AllCanon (t : ts)

-- | 'iterSubstTy' above @Zero@ keeps @TVar Zero@.
iterSubstVarZero :: foreach (c :: Nat) (ts :: List Ty) -> iterSubstTy (Succ c) ts (TVar Zero) :~: TVar Zero
iterSubstVarZero _ [] = Refl
iterSubstVarZero c (_ : ts) = case iterSubstVarZero (Succ c) ts of
    Refl -> Refl

-- | 'iterSubstE' above @Zero@ keeps @EVar Zero@.
iterSubstEVarZero :: foreach (c :: Nat) (ts :: List Ty) -> iterSubstE (Succ c) ts (EVar Zero) :~: EVar Zero
iterSubstEVarZero _ [] = Refl
iterSubstEVarZero c (_ : ts) = case iterSubstEVarZero (Succ c) ts of
    Refl -> Refl

-- | 'iterSubstCo' at @d@ keeps any @CoVar x@ with @x < d@.
iterSubstCoVarBelow :: foreach (d :: Nat) (ts :: List Ty) (x :: Nat) -> LTNat x d -> iterSubstCo d ts (CoVar x) :~: CoVar x
iterSubstCoVarBelow _ [] _ _ = Refl
iterSubstCoVarBelow d (_ : ts) x lt = case iterSubstCoVarBelow (Succ d) ts x (ltSuccR lt) of
    Refl -> case thickLt d x lt of
        Refl -> Refl

-- | 'iterSubstTy' commutes with @shiftTy Zero@.
iterSubstShiftTy ::
    foreach (c :: Nat) (ts :: List Ty) (t :: Ty) ->
    iterSubstTy (Succ c) ts (shiftTy Zero t) :~: shiftTy Zero (iterSubstTy c ts t)
iterSubstShiftTy _ [] _ = Refl
iterSubstShiftTy c (u : ts) t = case iterSubstShiftTy (Succ c) ts t of
    Refl -> case shiftSubstTy Zero c LEZero (shiftReplN c (typeRepl u)) (iterSubstTy (Succ c) ts t) of
        Refl -> Refl

-- | 'iterSubstE' commutes with @shiftE Zero@.
iterSubstShiftE ::
    foreach (c :: Nat) (ts :: List Ty) (e :: Expr) ->
    iterSubstE (Succ c) ts (shiftE Zero e) :~: shiftE Zero (iterSubstE c ts e)
iterSubstShiftE _ [] _ = Refl
iterSubstShiftE c (u : ts) e = case iterSubstShiftE (Succ c) ts e of
    Refl -> case shiftSubstE Zero c LEZero (shiftReplN c (typeRepl u)) (iterSubstE (Succ c) ts e) of
        Refl -> Refl

-- | Type-variable case of 'substParamsEqIter'.
substParamsEqIterVar ::
    foreach (d :: Nat) (ts :: List Ty) (x :: Nat) ->
    AllCanon ts ->
    LTNat x (addNat d (lenTys ts)) ->
    nthTy (idVarsPrefix d ts) x :~: iterSubstTy d ts (TVar x)
substParamsEqIterVar Zero [] _ _ lt = case lt of {}
substParamsEqIterVar Zero (u : us) Zero (ACCons canon _) _ = case iterSubstVarZero Zero us of
    Refl -> case canon of
        Refl -> Refl
substParamsEqIterVar Zero (u : us) (Succ y) (ACCons _ ac) lt =
    case iterSubstShiftTy Zero us (TVar y) of
        Refl -> case substShiftTy Zero (typeRepl u) (iterSubstTy Zero us (TVar y)) of
            Refl -> substParamsEqIterVar Zero us y ac (invLTSucc lt)
substParamsEqIterVar (Succ d) ts Zero _ _ = case iterSubstVarZero d ts of
    Refl -> Refl
substParamsEqIterVar (Succ d) ts (Succ y) ac lt =
    case shiftNthTy Zero (idVarsPrefix d ts) y of
        Refl -> case iterSubstShiftTy d ts (TVar y) of
            Refl -> case substParamsEqIterVar d ts y ac (invLTSucc lt) of
                Refl -> Refl

-- | Expression-variable case of 'substParamsEqIter'.
substParamsEqIterEVar ::
    foreach (d :: Nat) (ts :: List Ty) (x :: Nat) ->
    LTNat x (addNat d (lenTys ts)) ->
    unreflect (nthTy (idVarsPrefix d ts) x) :~: iterSubstE d ts (EVar x)
substParamsEqIterEVar Zero [] _ lt = case lt of {}
substParamsEqIterEVar Zero (_ : us) Zero _ = case iterSubstEVarZero Zero us of
    Refl -> Refl
substParamsEqIterEVar Zero (u : us) (Succ y) lt =
    case iterSubstShiftE Zero us (EVar y) of
        Refl -> case substShiftE Zero (typeRepl u) (iterSubstE Zero us (EVar y)) of
            Refl -> substParamsEqIterEVar Zero us y (invLTSucc lt)
substParamsEqIterEVar (Succ d) ts Zero _ = case iterSubstEVarZero d ts of
    Refl -> Refl
substParamsEqIterEVar (Succ d) ts (Succ y) lt =
    case shiftNthTy Zero (idVarsPrefix d ts) y of
        Refl -> case shiftUnreflect Zero (nthTy (idVarsPrefix d ts) y) of
            Refl -> case iterSubstShiftE d ts (EVar y) of
                Refl -> case substParamsEqIterEVar d ts y (invLTSucc lt) of
                    Refl -> Refl

-- | Coercion-variable case of 'substParamsEqIter'.
substParamsEqIterCoVar ::
    foreach (d :: Nat) (ts :: List Ty) (x :: Nat) ->
    LTNat x d ->
    coVarBelow d x :~: iterSubstCo d ts (CoVar x)
substParamsEqIterCoVar d ts x lt = case ltNatTrue x d lt of
    Refl -> case iterSubstCoVarBelow d ts x lt of
        Refl -> Refl

"""

def gen_shift_params():
    out = []
    for sort in ALL:
        X = TYPE[sort]
        p = PFN[sort]; sh = shfn(sort)
        out.append(f"shiftParamsD{sort} :: foreach (d :: Nat) (c :: Nat) (ts :: List Ty) (t :: {X}) -> {sh} (addNat d c) ({p} d ts t) :~: {p} d (shiftTys (addNat d c) ts) t")
        if sort in SORTS or sort in NOVAR_SORTS:
            if sort == 'Ty':
                out.append("shiftParamsDTy d c ts (TVar x) = shiftNthTy (addNat d c) ts x")
            elif sort == 'Co':
                out.append("shiftParamsDCo d c _ (CoVar x) = shiftCoVarBelow d c x")
            elif sort == 'E':
                out.append("shiftParamsDE d c ts (EVar x) = case shiftUnreflect (addNat d c) (nthTy ts x) of\n    Refl -> case shiftNthTy (addNat d c) ts x of\n        Refl -> Refl")
            for ctor, fields in CTORS[sort]:
                pats = []; calls = []; has_b = False
                for k, (fs, b) in enumerate(fields):
                    if fs in STATIC_FIELDS:
                        pats.append('_')
                    else:
                        v = f"a{k}"
                        pats.append(v)
                        if b:
                            has_b = True
                            calls.append(f"shiftParamsD{fs} (Succ d) c (TVar Zero : shiftTys Zero ts) {v}")
                        else:
                            calls.append(f"shiftParamsD{fs} d c ts {v}")
                if has_b:
                    calls.insert(0, "shiftShiftTys (LEZero :: LE Zero (addNat d c)) ts")
                px = f"({ctor} {' '.join(pats)})" if pats else ctor
                dpat = 'd' if calls else '_'
                cpat = 'c' if calls else '_'
                tspat = 'ts' if calls else '_'
                out.append(f"shiftParamsD{sort} {dpat} {cpat} {tspat} {px} = {nest(calls)}")
        else:
            el = LISTS[sort][0]
            out.append(f"shiftParamsD{sort} _ _ _ [] = Refl")
            out.append(f"shiftParamsD{sort} d c ts (a : as) = {nest([f'shiftParamsD{el} d c ts a', f'shiftParamsD{sort} d c ts as'])}")
        out.append("")
    out.append("-- | Top-level wrappers for 'shiftParamsD'.")
    out.append("shiftParamsKindU :: foreach (c :: Nat) (ts :: List Ty) (k :: Kind) -> shiftKind c (substParamsKind ts k) :~: substParamsKind (shiftTys c ts) k")
    out.append("shiftParamsKindU c ts k = shiftParamsDK Zero c ts k")
    out.append("shiftParamsU :: foreach (c :: Nat) (ts :: List Ty) (f :: Ty) -> shiftTy c (substParams ts f) :~: substParams (shiftTys c ts) f")
    out.append("shiftParamsU c ts f = shiftParamsDTy Zero c ts f")
    out.append("shiftParamsListU :: foreach (c :: Nat) (ts :: List Ty) (us :: List Ty) -> shiftTys c (substParamsList ts us) :~: substParamsList (shiftTys c ts) us")
    out.append("shiftParamsListU c ts us = shiftParamsDTys Zero c ts us\n")
    return "\n".join(out)

def gen_subst_params():
    out = []
    for sort in ALL:
        X = TYPE[sort]
        p = PFN[sort]; su = sufn(sort)
        out.append(f"substParamsDU{sort} :: foreach (d :: Nat) (c :: Nat) (k0 :: Co) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (t :: {X}) -> {su} (addNat d c) (cohRepl k0 e0) ({p} d ts t) :~: {p} d (substTys (addNat d c) (cohRepl k0 e0) ts) t")
        if sort in SORTS or sort in NOVAR_SORTS:
            if sort == 'Ty':
                out.append("substParamsDUTy d c k0 e0 _ ts (TVar x) = substNthTy (addNat d c) (cohRepl k0 e0) ts x")
            elif sort == 'Co':
                out.append("substParamsDUCo d c k0 e0 _ _ (CoVar x) = substCoVarBelow d c (cohRepl k0 e0) x")
            elif sort == 'E':
                out.append("substParamsDUE d c k0 e0 ur ts (EVar x) = case substUnreflect (addNat d c) k0 e0 (nthTy ts x) ur of\n    Refl -> case substNthTy (addNat d c) (cohRepl k0 e0) ts x of\n        Refl -> Refl")
            for ctor, fields in CTORS[sort]:
                pats = []; calls = []; has_b = False
                for k, (fs, b) in enumerate(fields):
                    if fs in STATIC_FIELDS:
                        pats.append('_')
                    else:
                        v = f"a{k}"
                        pats.append(v)
                        if b:
                            has_b = True
                            calls.append(f"substParamsDU{fs} (Succ d) c (shiftCo Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) (TVar Zero : shiftTys Zero ts) {v}")
                        else:
                            calls.append(f"substParamsDU{fs} d c k0 e0 ur ts {v}")
                if has_b:
                    calls = ["shiftCohRepl Zero k0 e0", "shiftSubstTys Zero (addNat d c) LEZero (cohRepl k0 e0) ts"] + calls
                px = f"({ctor} {' '.join(pats)})" if pats else ctor
                args = "d c k0 e0 ur ts" if calls else "_ _ _ _ _ _"
                out.append(f"substParamsDU{sort} {args} {px} = {nest(calls)}")
        else:
            el = LISTS[sort][0]
            out.append(f"substParamsDU{sort} _ _ _ _ _ _ [] = Refl")
            out.append(f"substParamsDU{sort} d c k0 e0 ur ts (a : as) = {nest([f'substParamsDU{el} d c k0 e0 ur ts a', f'substParamsDU{sort} d c k0 e0 ur ts as'])}")
        out.append("")
    out.append("-- | Top-level wrappers for 'substParamsDU'.")
    out.append("substParamsKindU :: foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (k :: Kind) -> substKind c (cohRepl k0 e0) (substParamsKind ts k) :~: substParamsKind (substTys c (cohRepl k0 e0) ts) k")
    out.append("substParamsKindU c k0 e0 ur ts k = substParamsDUK Zero c k0 e0 ur ts k")
    out.append("substParamsU :: foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (f :: Ty) -> substTy c (cohRepl k0 e0) (substParams ts f) :~: substParams (substTys c (cohRepl k0 e0) ts) f")
    out.append("substParamsU c k0 e0 ur ts f = substParamsDUTy Zero c k0 e0 ur ts f")
    out.append("substParamsListU :: foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (us :: List Ty) -> substTys c (cohRepl k0 e0) (substParamsList ts us) :~: substParamsList (substTys c (cohRepl k0 e0) ts) us")
    out.append("substParamsListU c k0 e0 ur ts us = substParamsDUTys Zero c k0 e0 ur ts us\n")
    return "\n".join(out)

def gen_subst_params_inst():
    uc = "(CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero))))"
    out = []
    for sort in ALL:
        X = TYPE[sort]
        p = PFN[sort]; su = sufn(sort)
        out.append(f"substParamsInstD{sort} :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (t :: {X}) -> {su} d (cohRepl {uc} e0) ({p} (Succ d) ts t) :~: {p} d (substTys d (cohRepl {uc} e0) ts) t")
        if sort in SORTS or sort in NOVAR_SORTS:
            if sort == 'Ty':
                out.append(f"substParamsInstDTy d e0 _ ts (TVar x) = substNthTy d (cohRepl {uc} e0) ts x")
            elif sort == 'Co':
                out.append("substParamsInstDCo d e0 _ _ (CoVar x) = substCoVarBelowDec d e0 x")
            elif sort == 'E':
                out.append(f"substParamsInstDE d e0 ur ts (EVar x) = case substUnreflect d {uc} e0 (nthTy ts x) ur of\n    Refl -> case substNthTy d (cohRepl {uc} e0) ts x of\n        Refl -> Refl")
            for ctor, fields in CTORS[sort]:
                pats = []; calls = []; has_b = False
                for k, (fs, b) in enumerate(fields):
                    if fs in STATIC_FIELDS:
                        pats.append('_')
                    else:
                        v = f"a{k}"
                        pats.append(v)
                        if b:
                            has_b = True
                            calls.append(f"substParamsInstD{fs} (Succ d) (shiftE Zero e0) (shiftUR Zero e0 ur) (TVar Zero : shiftTys Zero ts) {v}")
                        else:
                            calls.append(f"substParamsInstD{fs} d e0 ur ts {v}")
                if has_b:
                    calls = [f"shiftCohRepl Zero {uc} e0", f"shiftSubstTys Zero d LEZero (cohRepl {uc} e0) ts"] + calls
                px = f"({ctor} {' '.join(pats)})" if pats else ctor
                args = "d e0 ur ts" if calls else "_ _ _ _"
                out.append(f"substParamsInstD{sort} {args} {px} = {nest(calls)}")
        else:
            el = LISTS[sort][0]
            out.append(f"substParamsInstD{sort} _ _ _ _ [] = Refl")
            out.append(f"substParamsInstD{sort} d e0 ur ts (a : as) = {nest([f'substParamsInstD{el} d e0 ur ts a', f'substParamsInstD{sort} d e0 ur ts as'])}")
        out.append("")
    return "\n".join(out)

def gen_subst_params_shift():
    out = []
    for sort in ALL:
        X = TYPE[sort]
        p = PFN[sort]; sh = shfn(sort)
        out.append(f"substParamsShiftD{sort} :: foreach (d :: Nat) (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (t :: {X}) -> InsertList (addNat d c) u ts ts' -> {p} d ts' ({sh} (addNat d c) t) :~: {p} d ts t")
        if sort in SORTS or sort in NOVAR_SORTS:
            if sort == 'Ty':
                out.append("substParamsShiftDTy d c _ ts ts' (TVar x) ins = insertNthTy (addNat d c) ts ts' x ins")
            elif sort == 'Co':
                out.append("substParamsShiftDCo d c _ _ _ (CoVar x) _ = coVarBelowShift d c x")
            elif sort == 'E':
                out.append("substParamsShiftDE d c _ ts ts' (EVar x) ins = case insertNthTy (addNat d c) ts ts' x ins of\n    Refl -> Refl")
            for ctor, fields in CTORS[sort]:
                pats = []; calls = []
                for k, (fs, b) in enumerate(fields):
                    if fs in STATIC_FIELDS:
                        pats.append('_')
                    else:
                        v = f"a{k}"
                        pats.append(v)
                        if b:
                            calls.append(f"substParamsShiftD{fs} (Succ d) c (shiftTy Zero u) (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero ts') {v} (InsLS (insertListShift (addNat d c) u ts ts' ins))")
                        else:
                            calls.append(f"substParamsShiftD{fs} d c u ts ts' {v} ins")
                px = f"({ctor} {' '.join(pats)})" if pats else ctor
                if calls:
                    has_b = any(b for _, b in fields)
                    upat = 'u' if has_b else 'u'
                    out.append(f"substParamsShiftD{sort} d c {upat} ts ts' {px} ins = {nest(calls)}")
                else:
                    out.append(f"substParamsShiftD{sort} _ _ _ _ _ {px} _ = Refl")
        else:
            el = LISTS[sort][0]
            out.append(f"substParamsShiftD{sort} _ _ _ _ _ [] _ = Refl")
            out.append(f"substParamsShiftD{sort} d c u ts ts' (a : as) ins = {nest([f'substParamsShiftD{el} d c u ts ts\' a ins', f'substParamsShiftD{sort} d c u ts ts\' as ins'])}")
        out.append("")
    out.append("substParamsShiftKind :: foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (k :: Kind) -> InsertList c u ts ts' -> substParamsKind ts' (shiftKind c k) :~: substParamsKind ts k")
    out.append("substParamsShiftKind c u ts ts' k ins = substParamsShiftDK Zero c u ts ts' k ins")
    out.append("substParamsShiftTy :: foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (t :: Ty) -> InsertList c u ts ts' -> substParams ts' (shiftTy c t) :~: substParams ts t")
    out.append("substParamsShiftTy c u ts ts' t ins = substParamsShiftDTy Zero c u ts ts' t ins")
    out.append("substParamsShiftTys :: foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (us :: List Ty) -> InsertList c u ts ts' -> substParamsList ts' (shiftTys c us) :~: substParamsList ts us")
    out.append("substParamsShiftTys c u ts ts' us ins = substParamsShiftDTys Zero c u ts ts' us ins\n")
    return "\n".join(out)

def gen_shift_comp():
    out = []
    for sort in ALL:
        X = TYPE[sort]
        p = PFN[sort]; sh = shfn(sort)
        out.append(f"substParamsShiftCompD{sort} :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Ty) (ts' :: List Ty) (t :: {X}) -> ShiftIns c ts ts' -> {p} (Succ d) ts' ({sh} c t) :~: {sh} c ({p} d ts t)")
        if sort in SORTS or sort in NOVAR_SORTS:
            if sort == 'Ty':
                out.append("substParamsShiftCompDTy c _ _ ts ts' (TVar x) si = shiftInsNth c ts ts' x si")
            elif sort == 'Co':
                out.append("substParamsShiftCompDCo c d le _ _ (CoVar x) _ = case shiftCoVarBelowLe c d le x of\n    Refl -> Refl")
            elif sort == 'E':
                out.append("substParamsShiftCompDE c _ _ ts ts' (EVar x) si = case shiftInsNth c ts ts' x si of\n    Refl -> case shiftUnreflect c (nthTy ts x) of\n        Refl -> Refl")
            for ctor, fields in CTORS[sort]:
                pats = []; calls = []
                for k, (fs, b) in enumerate(fields):
                    if fs in STATIC_FIELDS:
                        pats.append('_')
                    else:
                        v = f"a{k}"
                        pats.append(v)
                        if b:
                            calls.append(f"substParamsShiftCompD{fs} (Succ c) (Succ d) (LESucc le) (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero ts') {v} (SIS (IsList ts) (IsList ts') si)")
                        else:
                            calls.append(f"substParamsShiftCompD{fs} c d le ts ts' {v} si")
                px = f"({ctor} {' '.join(pats)})" if pats else ctor
                if calls:
                    out.append(f"substParamsShiftCompD{sort} c d le ts ts' {px} si = {nest(calls)}")
                else:
                    out.append(f"substParamsShiftCompD{sort} _ _ _ _ _ {px} _ = Refl")
        else:
            el = LISTS[sort][0]
            out.append(f"substParamsShiftCompD{sort} _ _ _ _ _ [] _ = Refl")
            out.append(f"substParamsShiftCompD{sort} c d le ts ts' (a : as) si = {nest([f'substParamsShiftCompD{el} c d le ts ts\' a si', f'substParamsShiftCompD{sort} c d le ts ts\' as si'])}")
        out.append("")
    return "\n".join(out)

def gen_comp():
    out = []
    for sort in ALL:
        X = TYPE[sort]
        p = PFN[sort]
        out.append(f"substParamsCompD{sort} :: foreach (d :: Nat) (ts :: List Ty) (us :: List Ty) (t :: {X}) -> {p} d ts ({p} d us t) :~: {p} d (substParamsListD d ts us) t")
        if sort in SORTS or sort in NOVAR_SORTS:
            if sort == 'Ty':
                out.append("substParamsCompDTy d ts us (TVar x) = substParamsNthD d ts us x")
            elif sort == 'Co':
                out.append("substParamsCompDCo d ts _ (CoVar x) = coVarBelowIdem d ts x")
            elif sort == 'E':
                out.append("substParamsCompDE d ts us (EVar x) = case substParamsUnreflectD d ts (nthTy us x) of\n    Refl -> case substParamsNthD d ts us x of\n        Refl -> Refl")
            for ctor, fields in CTORS[sort]:
                pats = []; calls = []; has_b = False
                for k, (fs, b) in enumerate(fields):
                    if fs in STATIC_FIELDS:
                        pats.append('_')
                    else:
                        v = f"a{k}"
                        pats.append(v)
                        if b:
                            has_b = True
                            calls.append(f"substParamsCompD{fs} (Succ d) (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero us) {v}")
                        else:
                            calls.append(f"substParamsCompD{fs} d ts us {v}")
                if has_b:
                    calls.append("substParamsShiftCompDTys Zero d LEZero ts (TVar Zero : shiftTys Zero ts) us SIZ")
                px = f"({ctor} {' '.join(pats)})" if pats else ctor
                args = "d ts us" if calls else "_ _ _"
                out.append(f"substParamsCompD{sort} {args} {px} = {nest(calls)}")
        else:
            el = LISTS[sort][0]
            out.append(f"substParamsCompD{sort} _ _ _ [] = Refl")
            out.append(f"substParamsCompD{sort} d ts us (a : as) = {nest([f'substParamsCompD{el} d ts us a', f'substParamsCompD{sort} d ts us as'])}")
        out.append("")
    out.append("substParamsKindComp :: foreach (ts :: List Ty) (us :: List Ty) (k :: Kind) -> substParamsKind ts (substParamsKind us k) :~: substParamsKind (substParamsList ts us) k")
    out.append("substParamsKindComp ts us k = substParamsCompDK Zero ts us k")
    out.append("substParamsComp :: foreach (ts :: List Ty) (us :: List Ty) (f :: Ty) -> substParams ts (substParams us f) :~: substParams (substParamsList ts us) f")
    out.append("substParamsComp ts us f = substParamsCompDTy Zero ts us f")
    out.append("substParamsListComp :: foreach (ts :: List Ty) (us :: List Ty) (vs :: List Ty) -> substParamsList ts (substParamsList us vs) :~: substParamsList (substParamsList ts us) vs")
    out.append("substParamsListComp ts us vs = substParamsCompDTys Zero ts us vs\n")
    return "\n".join(out)

def gen_eq_iter():
    out = []
    # 1. Tiny 2-line constructor distribution helpers for iterSubst*.
    for sort in ALL:
        X = TYPE[sort]
        it = IFN[sort]
        if sort in SORTS or sort in NOVAR_SORTS:
            for ctor, fields in CTORS[sort]:
                if not fields:
                    out.append(f"iterDist{ctor} :: foreach (d :: Nat) (ts :: List Ty) -> {it} d ts {ctor} :~: {ctor}")
                    out.append(f"iterDist{ctor} _ [] = Refl")
                    out.append(f"iterDist{ctor} d (_ : ts) = case iterDist{ctor} (Succ d) ts of\n    Refl -> Refl\n")
                else:
                    vs = [f"a{k}" for k in range(len(fields))]
                    ftypes = [f"({vs[k]} :: {TYPE[fs]})" for k, (fs, _) in enumerate(fields)]
                    rhs_args = []
                    for k, (fs, b) in enumerate(fields):
                        v = vs[k]
                        if fs in STATIC_FIELDS:
                            rhs_args.append(v)
                        else:
                            dd = "(Succ d)" if b else "d"
                            rhs_args.append(f"({IFN[fs]} {dd} ts {v})")
                    out.append(f"iterDist{ctor} :: foreach (d :: Nat) (ts :: List Ty) {' '.join(ftypes)} -> {it} d ts ({ctor} {' '.join(vs)}) :~: {ctor} {' '.join(rhs_args)}")
                    out.append(f"iterDist{ctor} _ [] {' '.join(['_' for _ in vs])} = Refl")
                    out.append(f"iterDist{ctor} d (_ : ts) {' '.join(vs)} = case iterDist{ctor} (Succ d) ts {' '.join(vs)} of\n    Refl -> Refl\n")
        else:
            el = LISTS[sort][0]
            out.append(f"iterDistNil{sort} :: foreach (d :: Nat) (ts :: List Ty) -> {it} d ts [] :~: []")
            out.append(f"iterDistNil{sort} _ [] = Refl")
            out.append(f"iterDistNil{sort} d (_ : ts) = case iterDistNil{sort} (Succ d) ts of\n    Refl -> Refl\n")
            out.append(f"iterDistCons{sort} :: foreach (d :: Nat) (ts :: List Ty) (a :: {TYPE[el]}) (as :: {X}) -> {it} d ts (a : as) :~: {IFN[el]} d ts a : {it} d ts as")
            out.append(f"iterDistCons{sort} _ [] _ _ = Refl")
            out.append(f"iterDistCons{sort} d (_ : ts) a as = case iterDistCons{sort} (Succ d) ts a as of\n    Refl -> Refl\n")

    # 2. substParamsEqIter* driven by Scoped*.
    for sort in ALL:
        X = TYPE[sort]
        p = PFN[sort]; it = IFN[sort]
        out.append(f"substParamsEqIter{sort} :: foreach (d :: Nat) (ts :: List Ty) (t :: {X}) -> AllCanon ts -> Scoped{sort} d (addNat d (lenTys ts)) t -> {p} d (idVarsPrefix d ts) t :~: {it} d ts t")
        if sort in SORTS or sort in NOVAR_SORTS:
            pf = SPFX[sort]
            if sort == 'Ty':
                out.append("substParamsEqIterTyD d ts (TVar x) ac (STyVar lt) = substParamsEqIterVar d ts x ac lt")
            elif sort == 'Co':
                out.append("substParamsEqIterCo d ts (CoVar x) _ (SCoVar lt) = substParamsEqIterCoVar d ts x lt")
            elif sort == 'E':
                out.append("substParamsEqIterE d ts (EVar x) _ (SEVar lt) = substParamsEqIterEVar d ts x lt")
            fnname = "substParamsEqIterTyD" if sort == 'Ty' else f"substParamsEqIter{sort}"
            if sort == 'Ty':
                out[-2] = out[-2].replace("substParamsEqIterTy ::", "substParamsEqIterTyD ::")
            for ctor, fields in CTORS[sort]:
                t_pats = []; s_pats = []; calls = []; d_args = []
                for k, (fs, b) in enumerate(fields):
                    v = f"a{k}"
                    t_pats.append(v)
                    d_args.append(v)
                    if fs in STATIC_FIELDS:
                        continue
                    pv = f"p{k}"
                    s_pats.append(pv)
                    cfn = "substParamsEqIterTyD" if fs == 'Ty' else f"substParamsEqIter{fs}"
                    if b:
                        calls.append(f"{cfn} (Succ d) ts {v} ac {pv}")
                    else:
                        calls.append(f"{cfn} d ts {v} ac {pv}")
                calls.append(f"iterDist{ctor} d ts {' '.join(d_args)}" if d_args else f"iterDist{ctor} d ts")
                tx = f"({ctor} {' '.join(t_pats)})" if t_pats else ctor
                sx = f"({pf}{ctor} {' '.join(s_pats)})" if s_pats else f"{pf}{ctor}"
                acpat = 'ac' if s_pats else '_'
                out.append(f"{fnname} d ts {tx} {acpat} {sx} = {nest(calls)}")
        else:
            el = LISTS[sort][0]
            efn = "substParamsEqIterTyD" if el == 'Ty' else f"substParamsEqIter{el}"
            out.append(f"substParamsEqIter{sort} d ts [] _ S{sort}Nil = case iterDistNil{sort} d ts of\n    Refl -> Refl")
            out.append(f"substParamsEqIter{sort} d ts (a : as) ac (S{sort}Cons pa pas) = {nest([f'{efn} d ts a ac pa', f'substParamsEqIter{sort} d ts as ac pas', f'iterDistCons{sort} d ts a as'])}")
        out.append("")
    out.append("-- | Top-level equivalence of 'substParamsKind' and 'iterSubstKind' on scoped kinds.")
    out.append("substParamsEqIterKind :: foreach (ts :: List Ty) (k :: Kind) -> AllCanon ts -> ScopedK Zero (lenTys ts) k -> substParamsKind ts k :~: iterSubstKind Zero ts k")
    out.append("substParamsEqIterKind ts k ac sc = substParamsEqIterK Zero ts k ac sc\n")
    out.append("-- | Top-level equivalence of 'substParams' and 'iterSubstTy' on scoped types.")
    out.append("substParamsEqIterTy :: foreach (ts :: List Ty) (t :: Ty) -> AllCanon ts -> ScopedTy Zero (lenTys ts) t -> substParams ts t :~: iterSubstTy Zero ts t")
    out.append("substParamsEqIterTy ts t ac sc = substParamsEqIterTyD Zero ts t ac sc\n")
    return "\n".join(out)

print(PRELUDE + gen_shift_params() + gen_subst_params() + gen_subst_params_inst() + gen_subst_params_shift() + gen_shift_comp() + gen_comp() + gen_eq_iter())
