#!/usr/bin/env python3
"""Generate src/DHCore/Dep/Lemmas.hs: the commutation lemmas of the second
kernel for types, coercions and expressions.

Each lemma family has one equation for each constructor, and the equation
follows from the sorts of the fields and from the binders. The constructor
table (CTORS) must follow the datatypes of DHCore.Dep.Syntax.

Usage: scripts/gen-dep-lemmas.py > src/DHCore/Dep/Lemmas.hs
       then run fourmolu on the file.
"""

from gen_dep_binders import under_binders
# Generate the commutation lemma families of the second kernel (slice 1b).
SORTS = {
 'Ty': ('shiftTy','substTy','TVar','substVar'),
 'Co': ('shiftCo','substCo','CoVar','substCoVar'),
 'E':  ('shiftE','substE','EVar','substEVar'),
}
NOVAR_SORTS = {
 'K': ('shiftKind','substKind'),
 'RCo': ('shiftRCo','substRCo'),
 'RArg': ('shiftRArg','substRArg'),
}
LISTS = {'Tys':('Ty','shiftTys','substTys','List Ty'),
         'Cos':('Co','shiftCos','substCos','List Co'),
         'RArgs':('RArg','shiftRArgs','substRArgs','List RArg'),
         'Es':('E','shiftEs','substEs','List Expr')}
TYPE = {'K':'Kind','Ty':'Ty','Co':'Co','RCo':'RCo','RArg':'RArg','E':'Expr','Tys':'List Ty','Cos':'List Co','RArgs':'List RArg','Es':'List Expr'}
# constructors: name, fields; field = (sort or 'N'/'Tags'/'ExistsFlag', binder?)
CTORS = {
 'K':  [('KType',[]), ('KTy',[('Ty',0)]), ('KFun',[('K',0),('K',1)])],
 'Ty': [('TArr',[('Ty',0),('Ty',0)]), ('TAll',[('K',0),('Ty',1)]), ('TExists',[('ExistsFlag',0),('K',0),('Ty',1)]), ('TPi',[('Ty',0),('Ty',1)]),
        ('TCoArr',[('Ty',0),('Ty',0),('Ty',1)]), ('TCon',[('N',0)]), ('TApp',[('Ty',0),('Ty',0)]),
        ('TCast',[('Ty',0),('RCo',0)]), ('TPro',[('N',0),('N',0),('Tys',0),('Tys',0)]),
        ('TTm',[('E',0)])],
 'Co': [('CoRefl',[('Ty',0)]), ('CoSym',[('Co',0)]), ('CoTrans',[('Co',0),('Co',0)]), ('CoCon',[('N',0),('Cos',0)]),
        ('CoApp',[('Co',0),('Co',0)]), ('CoAppL',[('Co',0)]), ('CoAppR',[('Co',0)]),
        ('CoPro',[('N',0),('N',0),('Tys',0),('Cos',0)]), ('CoStep',[('E',0),('E',0)]), ('CoNth',[('N',0),('Co',0)]),
        ('CoField',[('N',0),('N',0),('Tys',0),('Cos',0),('Es',0),('Co',0)]), ('CoCall',[('E',0),('Cos',0)]),
        ('CoFieldR',[('N',0),('N',0),('Tys',0),('Cos',0),('Es',0),('RCo',0)]), ('CoCoArrL',[('RCo',0)]), ('CoCoArrR',[('RCo',0)]), ('CoAllDom',[('RCo',0)]),
        ('CoArr',[('Co',0),('Co',0)]), ('CoAll',[('K',0),('Co',1)]), ('CoExists',[('ExistsFlag',0),('Co',0)]), ('CoPi',[('Ty',0),('Co',1)]),
        ('CoPiD',[('Co',0),('Co',1)]), ('CoPiDom',[('Co',0)]),
        ('CoDom',[('Co',0)]), ('CoCod',[('Co',0)]), ('CoInst',[('Co',0),('Ty',0)]), ('CoGRefl',[('Ty',0),('Co',0)])],
 'RCo': [('RCoRefl',[('Ty',0)]), ('RCoSym',[('RCo',0)]), ('RCoTrans',[('RCo',0),('RCo',0)]),
         ('RCoSub',[('Co',0)]), ('RCoNew',[('N',0),('Tys',0)]), ('RCoArr',[('RCo',0),('RCo',0)]),
         ('RCoAll',[('K',0),('RCo',1)]), ('RCoExists',[('ExistsFlag',0),('RCo',0)]), ('RCoPi',[('Ty',0),('RCo',1)]), ('RCoPiD',[('RCo',0),('RCo',1)]), ('RCoCon',[('N',0),('RArgs',0)]),
         ('RCoApp',[('RCo',0),('Co',0)]), ('RCoDom',[('RCo',0)]), ('RCoCod',[('RCo',0)]),
         ('RCoInst',[('RCo',0),('Ty',0)]), ('RCoInstK',[('RCo',0),('Ty',0)]), ('RCoInstArr',[('RCo',0),('Ty',0)]),
         ('RCoPiDom',[('RCo',0)]), ('RCoInstR',[('RCo',0),('E',0)]), ('RCoCoInst',[('RCo',0),('Co',0)]),
         ('RCoField',[('N',0),('N',0),('Tys',0),('Cos',0),('Es',0),('RCo',0)])],
 'RArg': [('RANom',[('Co',0)]), ('RARep',[('RCo',0)]), ('RAPhant',[('Ty',0),('Ty',0)])],
 'E': [('ELam',[('Ty',0),('E',1)]), ('ELamR',[('Ty',0),('E',1)]), ('EApp',[('E',0),('E',0)]), ('ETLam',[('K',0),('E',1)]),
       ('ETApp',[('E',0),('Ty',0)]), ('ECoLam',[('Ty',0),('Ty',0),('E',1)]), ('EPack',[('Ty',0),('Ty',0),('E',0)]), ('EUnpackPack',[('Ty',0),('Ty',0),('E',0),('E',2)]), ('ECoApp',[('E',0),('Co',0)]),
       ('ECast',[('E',0),('Co',0)]), ('ECastR',[('E',0),('RCo',0)]), ('ECon',[('N',0),('N',0),('Tys',0),('Tags',0),('Tys',0),('Cos',0),('Es',0)]), ('ECase',[('E',0),('Ty',0),('Es',0)]),
       ('ECaseR',[('Ty',0),('E',0),('Co',0),('Ty',0),('Es',0)]), ('ELet',[('Ty',0),('E',0),('E',1)]), ('EFix',[('Ty',0),('E',1)]), ('ETy',[('Ty',0)]), ('EAbsurd',[('Ty',0),('Co',0)])],
}
ALL = ['K','Ty','Tys','Co','Cos','RCo','RArg','RArgs','E','Es']
def fn(sort, op):  # op in shift/subst
    if sort in SORTS: return SORTS[sort][0 if op=='shift' else 1]
    if sort in NOVAR_SORTS: return NOVAR_SORTS[sort][0 if op=='shift' else 1]
    return LISTS[sort][1 if op=='shift' else 2]
def lname(fam, sort): return fam + sort

# family: (signature template, args pattern for equation head, field call nonbinder, field call binder, binder prefix, var case)
def sig(fam, sort):
    X=TYPE[sort]; sh=fn(sort,'shift'); su=fn(sort,'subst')
    if fam=='substShift':
        return f"foreach (c :: Nat) (s :: Repl) (t :: {X}) -> {su} c s ({sh} c t) :~: t"
    if fam=='shiftShift':
        return f"forall (i :: Nat) (c :: Nat).\n    LE i c ->\n    foreach (t :: {X}) ->\n    {sh} (Succ c) ({sh} i t) :~: {sh} i ({sh} c t)"
    if fam=='shiftSubst':
        return f"foreach (i :: Nat) (c :: Nat) ->\n    LE i c ->\n    foreach (s :: Repl) (t :: {X}) ->\n    {su} (Succ c) (shiftRepl i s) ({sh} i t) :~: {sh} i ({su} c s t)"
    if fam=='shiftInst':
        return f"foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (t :: Repl) (b :: {X}) ->\n    {sh} c ({su} j t b) :~: {su} j (shiftRepl c t) ({sh} (Succ c) b)"
    if fam=='substSubst':
        return f"foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (s :: Repl) (t :: Repl) (b :: {X}) ->\n    {su} c s ({su} j t b) :~: {su} j (substRepl c s t) ({su} (Succ c) (shiftRepl j s) b)"
HEAD = {'substShift':'c s','shiftShift':'le','shiftSubst':'i c le s','shiftInst':'j c le t','substSubst':'j c le s t'}
WILD = {'substShift':'_ _','shiftShift':'_','shiftSubst':'_ _ _ _','shiftInst':'_ _ _ _','substSubst':'_ _ _ _ _'}
def call(fam, sort, field, depth):
    recursive_args = {
        'substShift': '{c} {s}',
        'shiftShift': '{le}',
        'shiftSubst': '{i} {c} {le} {s}',
        'shiftInst': '{j} {c} {le} {t}',
        'substSubst': '{j} {c} {le} {s} {t}',
    }[fam].format_map(under_binders(depth))
    return f"{lname(fam, sort)} {recursive_args} {field}"

# Each binder needs its own commutation proof for the lifted replacement.
PREFIX = {
 'substShift': [], 'shiftShift': [],
 'shiftSubst': ["shiftShiftRepl (LEZero :: LE Zero {i}) {s}"],
 'shiftInst': ["shiftShiftRepl (LEZero :: LE Zero {c}) {t}"],
 'substSubst': ["shiftSubstRepl Zero {c} LEZero {s} {t}", "shiftShiftRepl (LEZero :: LE Zero {j}) {s}"],
}
def varcase(fam, sort):
    V=SORTS[sort][2]; Y={'Ty':'Ty','Co':'Co','E':'E'}[sort]
    n=lname(fam,sort)
    return {
     'substShift': f"{n} c _ ({V} x) = case thickShiftVar c x of\n    Refl -> Refl",
     'shiftShift': f"{n} le ({V} x) = case shiftVarShiftVarE le x of\n    Refl -> Refl",
     'shiftSubst': f"{n} i c le s ({V} x) = shiftSubstVar{Y} x i c le s (tri x c) (dich i x)",
     'shiftInst': f"{n} j c le t ({V} x) = shiftInstVar{Y} x j c le t (tri x j)",
     'substSubst': f"{n} j c le s t ({V} x) = substSubstVar{Y} x j c le s t (tri x j)",
    }[fam]
def chain(calls, indent=1):
    if not calls: return "Refl"
    out=""
    for k,cl in enumerate(calls):
        out+= (("\n"+"    "*(indent+k-1)+"    Refl -> ") if k>0 else "") + f"case {cl} of"
    out+="\n"+"    "*(indent+len(calls)-1)+"    Refl -> Refl"
    return out
def gen_eq(fam, sort, ctor, fields):
    n=lname(fam,sort)
    names=[]; calls=[]
    for idx,(fs,b) in enumerate(fields):
        if fs in ('N','Tags','ExistsFlag'): names.append('_'); continue
        v=f"a{idx}"; names.append(v)
        calls.append(call(fam,fs,v,b))
    pat=f"({ctor} {' '.join(names)})" if names else ctor
    if not calls:
        return f"{n} {WILD[fam]} {pat} = Refl"
    pre = [proof.format_map(under_binders(depth))
           for depth in range(max((b for _, b in fields), default=0)) for proof in PREFIX[fam]]
    head = HEAD[fam]
    # wildcard unused head vars? keep head (GHC warns unused? no -Wunused-matches by default off)
    return f"{n} {head} {pat} = " + chain(pre+calls)
def gen_list(fam, lsort):
    el=LISTS[lsort][0]; n=lname(fam,lsort)
    return "\n".join([f"{n} {WILD[fam]} [] = Refl",
        f"{n} {HEAD[fam]} (x : xs) = "+chain([call(fam,el,'x',False), call(fam,lsort,'xs',False)])])
DOC = {
 'substShift': "A substitution at a fresh variable cancels a shift.",
 'shiftShift': "Two shifts commute: for @i <= c@.",
 'shiftSubst': "A shift commutes with a substitution above it: for @i <= c@.",
 'shiftInst': "A shift above a substitution moves into it: for @j <= c@.",
 'substSubst': "Two substitutions commute: for @j <= c@.",
}
out=[]
for fam in ['substShift','shiftShift','shiftSubst','shiftInst','substSubst']:
    for sort in ALL:
        n=lname(fam,sort)
        if sort==ALL[0]:
            out.append(f"-- | {DOC[fam]}")
        else:
            out.append(f"-- | '{lname(fam,'Ty')}' for {TYPE[sort]}.")
        s=sig(fam,sort)
        out.append(f"{n} ::\n    {s}" if '\n' in s or len(s)>80 else f"{n} :: {s}")
        if sort in SORTS:
            out.append(varcase(fam,sort))
            for ctor,fields in CTORS[sort]:
                out.append(gen_eq(fam,sort,ctor,fields))
        elif sort in NOVAR_SORTS:
            for ctor,fields in CTORS[sort]:
                out.append(gen_eq(fam,sort,ctor,fields))
        else:
            out.append(gen_list(fam,sort))
        out.append("")
    # Repl lemma
    n=lname(fam,'Repl')
    rs={'substShift':"foreach (c :: Nat) (s :: Repl) (t :: Repl) -> substRepl c s (shiftRepl c t) :~: t",
        'shiftShift':"forall (i :: Nat) (c :: Nat).\n    LE i c ->\n    foreach (t :: Repl) ->\n    shiftRepl (Succ c) (shiftRepl i t) :~: shiftRepl i (shiftRepl c t)",
        'shiftSubst':"foreach (i :: Nat) (c :: Nat) ->\n    LE i c ->\n    foreach (s :: Repl) (t :: Repl) ->\n    substRepl (Succ c) (shiftRepl i s) (shiftRepl i t) :~: shiftRepl i (substRepl c s t)",
        'shiftInst':"foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (t :: Repl) (b :: Repl) ->\n    shiftRepl c (substRepl j t b) :~: substRepl j (shiftRepl c t) (shiftRepl (Succ c) b)",
        'substSubst':"foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (s :: Repl) (t :: Repl) (b :: Repl) ->\n    substRepl c s (substRepl j t b) :~: substRepl j (substRepl c s t) (substRepl (Succ c) (shiftRepl j s) b)"}[fam]
    out.append(f"-- | '{lname(fam,'Ty')}' for each replacement.")
    out.append(f"{n} ::\n    {rs}" if '\n' in rs or len(rs)>80 else f"{n} :: {rs}")
    out.append(f"{n} {HEAD[fam]} (Repl a0 a1 a2) = "+chain([call(fam,'Ty','a0',False),call(fam,'Co','a1',False),call(fam,'E','a2',False)]))
    out.append("")
FAMILIES = "\n".join(out)

SORTSV = {'Ty':('shiftTy','substTy','TVar','substVar'),
         'Co':('shiftCo','substCo','CoVar','substCoVar'),
         'E':('shiftE','substE','EVar','substEVar')}
T = r'''
-- | The variable case of 'shiftSubst@Y@'.
shiftSubstVar@Y@ ::
    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) ->
    Tri x c ->
    Dich i x ->
    @VF@ (shiftRepl i s) (thick (Succ c) (shiftVar i x)) :~: @SH@ i (@VF@ s (thick c x))
shiftSubstVar@Y@ x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of
            Refl -> Refl
shiftSubstVar@Y@ x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of
            Refl -> Refl
shiftSubstVar@Y@ _ i c le s (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of
            Refl -> case s of
                Repl _ _ _ -> Refl
shiftSubstVar@Y@ _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of
                Refl -> Refl

-- | The variable case of 'shiftInst@Y@'.
shiftInstVar@Y@ ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) ->
    Tri x j ->
    @SH@ c (@VF@ t (thick j x)) :~: @VF@ (shiftRepl c t) (thick j (shiftVar (Succ c) x))
shiftInstVar@Y@ x j c le _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVar@Y@ _ j c le t (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
shiftInstVar@Y@ _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

-- | The variable case of 'substSubst@Y@'.
substSubstVar@Y@ ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Tri x j ->
    @SU@ c s (@VF@ t (thick j x))
        :~: @SU@ j (substRepl c s t) (@VF@ (shiftRepl j s) (thick (Succ c) x))
substSubstVar@Y@ x j c le _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVar@Y@ _ j c le _ t (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
substSubstVar@Y@ _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAbove@Y@ y j c le s t jy (tri y c)

{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVar@Y@'. -}
substSubstAbove@Y@ ::
    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) ->
    LE j y ->
    Tri y c ->
    @SU@ c s (@V@ y)
        :~: @SU@ j (substRepl c s t) (@VF@ (shiftRepl j s) (thick (Succ c) (Succ y)))
substSubstAbove@Y@ y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of
            Refl -> Refl
substSubstAbove@Y@ _ j c _ s t _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case s of
            Repl s0 s1 s2 -> case substShift@Y@ j (substRepl c (Repl s0 s1 s2) t) @PROJ@ of
                Refl -> Refl
substSubstAbove@Y@ _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of
            Refl -> Refl
'''
PROJ={'Ty':'s0','Co':'s1','E':'s2'}
out=[]
for Y,(sh,su,V,VF) in SORTSV.items():
    out.append(T.replace('@Y@',Y).replace('@SH@',sh).replace('@SU@',su).replace('@V@',V).replace('@VF@',VF).replace('@PROJ@',PROJ[Y]))
VARS = "\n".join(out)

HEADER = r'''{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Equational lemmas about the shift and substitution functions of
"DHCore.Dep.Syntax", for types, coercions and expressions and their lists.
The three sorts are mutually recursive, because a type can contain an
expression ('TTm'). The lemmas have the statements of "DHCore.Lemmas",
with replacements ('Repl') for the substituted variable. See Note
[Variable lemmas by comparison] in "DHCore.Arith".

scripts/gen-dep-lemmas.py generates this module from a table of the
constructors.
-}
module DHCore.Dep.Lemmas (
    substShiftK (..),
    substShiftTy (..),
    substShiftTys (..),
    substShiftCo (..),
    substShiftCos (..),
    substShiftRCo (..),
    substShiftRArg (..),
    substShiftRArgs (..),
    substShiftE (..),
    substShiftEs (..),
    substShiftRepl (..),
    shiftShiftK (..),
    shiftShiftTy (..),
    shiftShiftTys (..),
    shiftShiftCo (..),
    shiftShiftCos (..),
    shiftShiftRCo (..),
    shiftShiftRArg (..),
    shiftShiftRArgs (..),
    shiftShiftE (..),
    shiftShiftEs (..),
    shiftShiftRepl (..),
    shiftSubstK (..),
    shiftSubstTy (..),
    shiftSubstTys (..),
    shiftSubstCo (..),
    shiftSubstCos (..),
    shiftSubstRCo (..),
    shiftSubstRArg (..),
    shiftSubstRArgs (..),
    shiftSubstE (..),
    shiftSubstEs (..),
    shiftSubstRepl (..),
    shiftInstK (..),
    shiftInstTy (..),
    shiftInstTys (..),
    shiftInstCo (..),
    shiftInstCos (..),
    shiftInstRCo (..),
    shiftInstRArg (..),
    shiftInstRArgs (..),
    shiftInstE (..),
    shiftInstEs (..),
    shiftInstRepl (..),
    substSubstK (..),
    substSubstTy (..),
    substSubstTys (..),
    substSubstCo (..),
    substSubstCos (..),
    substSubstRCo (..),
    substSubstRArg (..),
    substSubstRArgs (..),
    substSubstE (..),
    substSubstEs (..),
    substSubstRepl (..),
) where

import DHCore.Arith
import DHCore.Dep.Syntax
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

'''
print(HEADER + FAMILIES + "\n" + VARS)
