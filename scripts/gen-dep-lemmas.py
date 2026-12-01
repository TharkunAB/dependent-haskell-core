#!/usr/bin/env python3
"""Generate src/DHCore/Dep/Lemmas.hs: the commutation lemmas of the second
kernel for types, coercions and expressions.

Each lemma family has one equation for each constructor, and the equation
follows from the sorts of the fields and from the binders. The constructor
table (CTORS) must follow the datatypes of DHCore.Dep.Syntax.

Usage: scripts/gen-dep-lemmas.py > src/DHCore/Dep/Lemmas.hs
       then run fourmolu on the file.
"""
# Generate the commutation lemma families of the second kernel (slice 1b).
import sys
SORTS = {
 'Ty': ('shiftTy','substTy','TVar','substVar'),
 'Co': ('shiftCo','substCo','CoVar','substCoVar'),
 'E':  ('shiftE','substE','EVar','substEVar'),
}
NOVAR_SORTS = {
 'RCo': ('shiftRCo','substRCo'),
 'RArg': ('shiftRArg','substRArg'),
}
LISTS = {'Tys':('Ty','shiftTys','substTys','List Ty'),
         'Cos':('Co','shiftCos','substCos','List Co'),
         'RArgs':('RArg','shiftRArgs','substRArgs','List RArg'),
         'Es':('E','shiftEs','substEs','List Expr')}
TYPE = {'Ty':'Ty','Co':'Co','RCo':'RCo','RArg':'RArg','E':'Expr','Tys':'List Ty','Cos':'List Co','RArgs':'List RArg','Es':'List Expr'}
# constructors: name, fields; field = (sort or 'N'/'K', binder?)
CTORS = {
 'Ty': [('TArr',[('Ty',0),('Ty',0)]), ('TAll',[('K',0),('Ty',1)]), ('TPi',[('Ty',0),('Ty',1)]),
        ('TCoArr',[('Ty',0),('Ty',0),('Ty',1)]), ('TCon',[('N',0),('Tys',0)]), ('TPro',[('N',0),('N',0),('Tys',0)]),
        ('TTm',[('E',0)])],
 'Co': [('CoRefl',[('Ty',0)]), ('CoSym',[('Co',0)]), ('CoTrans',[('Co',0),('Co',0)]), ('CoCon',[('N',0),('Cos',0)]),
        ('CoPro',[('N',0),('N',0),('Cos',0)]), ('CoStep',[('E',0),('E',0)]), ('CoNth',[('N',0),('Co',0)]),
        ('CoField',[('N',0),('N',0),('Tys',0),('Cos',0),('Es',0),('Co',0)]), ('CoCall',[('E',0),('Cos',0)]),
        ('CoFieldR',[('N',0),('N',0),('Tys',0),('Cos',0),('Es',0),('RCo',0)]), ('CoCoArrL',[('RCo',0)]), ('CoCoArrR',[('RCo',0)])],
 'RCo': [('RCoRefl',[('Ty',0)]), ('RCoSym',[('RCo',0)]), ('RCoTrans',[('RCo',0),('RCo',0)]),
         ('RCoSub',[('Co',0)]), ('RCoNew',[('N',0),('Tys',0)]), ('RCoArr',[('RCo',0),('RCo',0)]),
         ('RCoAll',[('K',0),('RCo',1)]), ('RCoPi',[('Ty',0),('RCo',1)]), ('RCoCon',[('N',0),('RArgs',0)]),
         ('RCoDom',[('RCo',0)]), ('RCoCod',[('RCo',0)]), ('RCoInst',[('RCo',0),('Ty',0)]),
         ('RCoPiDom',[('RCo',0)]), ('RCoInstR',[('RCo',0),('E',0)]), ('RCoCoInst',[('RCo',0),('Co',0)]),
         ('RCoField',[('N',0),('N',0),('Tys',0),('Cos',0),('Es',0),('RCo',0)])],
 'RArg': [('RANom',[('Co',0)]), ('RARep',[('RCo',0)]), ('RAPhant',[('Ty',0),('Ty',0)])],
 'E': [('ELam',[('Ty',0),('E',1)]), ('ELamR',[('Ty',0),('E',1)]), ('EApp',[('E',0),('E',0)]), ('ETLam',[('K',0),('E',1)]),
       ('ETApp',[('E',0),('Ty',0)]), ('ECoLam',[('Ty',0),('Ty',0),('E',1)]), ('ECoApp',[('E',0),('Co',0)]),
       ('ECast',[('E',0),('Co',0)]), ('ECastR',[('E',0),('RCo',0)]), ('ECon',[('N',0),('N',0),('Tys',0),('Tags',0),('Tys',0),('Cos',0),('Es',0)]), ('ECase',[('E',0),('Ty',0),('Es',0)]),
       ('ECaseR',[('Ty',0),('E',0),('Co',0),('Ty',0),('Es',0)]), ('ELet',[('Ty',0),('E',0),('E',1)]), ('EFix',[('Ty',0),('E',1)]), ('ETy',[('Ty',0)]), ('EAbsurd',[('Ty',0),('Co',0)])],
}
ALL = ['Ty','Tys','Co','Cos','RCo','RArg','RArgs','E','Es']
def fn(sort, op):  # op in shift/subst
    if sort in SORTS: return SORTS[sort][0 if op=='shift' else 1]
    if sort in NOVAR_SORTS: return NOVAR_SORTS[sort][0 if op=='shift' else 1]
    return LISTS[sort][1 if op=='shift' else 2]
def lname(fam, sort): return fam + sort

FAMS = {}
# family: (signature template, args pattern for equation head, field call nonbinder, field call binder, binder prefix, var case)
def sig(fam, sort):
    X=TYPE[sort]; sh=fn(sort,'shift'); su=fn(sort,'subst')
    if fam=='substShift':
        return f"foreach (c :: Nat) (s :: Repl) (t :: {X}) -> {su} c s ({sh} c t) :~: t"
    if fam=='shiftShift':
        return f"forall (i :: Nat) (c :: Nat).\n    Le i c ->\n    foreach (t :: {X}) ->\n    {sh} (Succ c) ({sh} i t) :~: {sh} i ({sh} c t)"
    if fam=='shiftSubst':
        return f"foreach (i :: Nat) (c :: Nat) ->\n    Le i c ->\n    foreach (s :: Repl) (t :: {X}) ->\n    {su} (Succ c) (shiftRepl i s) ({sh} i t) :~: {sh} i ({su} c s t)"
    if fam=='shiftInst':
        return f"foreach (j :: Nat) (c :: Nat) ->\n    Le j c ->\n    foreach (t :: Repl) (b :: {X}) ->\n    {sh} c ({su} j t b) :~: {su} j (shiftRepl c t) ({sh} (Succ c) b)"
    if fam=='substSubst':
        return f"foreach (j :: Nat) (c :: Nat) ->\n    Le j c ->\n    foreach (s :: Repl) (t :: Repl) (b :: {X}) ->\n    {su} c s ({su} j t b) :~: {su} j (substRepl c s t) ({su} (Succ c) (shiftRepl j s) b)"
HEAD = {'substShift':'c s','shiftShift':'le','shiftSubst':'i c le s','shiftInst':'j c le t','substSubst':'j c le s t'}
WILD = {'substShift':'_ _','shiftShift':'_','shiftSubst':'_ _ _ _','shiftInst':'_ _ _ _','substSubst':'_ _ _ _ _'}
def call(fam, sort, f, binder):
    n=lname(fam,sort)
    if not binder:
        return f"{n} {HEAD[fam]} {f}"
    return {
     'substShift': f"{n} (Succ c) (shiftRepl Zero s) {f}",
     'shiftShift': f"{n} (LeSucc le) {f}",
     'shiftSubst': f"{n} (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) {f}",
     'shiftInst': f"{n} (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) {f}",
     'substSubst': f"{n} (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) {f}",
    }[fam]
PREFIX = {
 'substShift': [], 'shiftShift': [],
 'shiftSubst': ["shiftShiftRepl (LeZero :: Le Zero i) s"],
 'shiftInst': ["shiftShiftRepl (LeZero :: Le Zero c) t"],
 'substSubst': ["shiftSubstRepl Zero c LeZero s t", "shiftShiftRepl (LeZero :: Le Zero j) s"],
}
def varcase(fam, sort):
    V=SORTS[sort][2]; Y={'Ty':'Ty','Co':'Co','E':'E'}[sort]
    n=lname(fam,sort)
    return {
     'substShift': f"{n} c _ ({V} x) = case thickShiftVar c x of\n    Refl -> Refl",
     'shiftShift': f"{n} le ({V} x) = case shiftVarShiftVar le x of\n    Refl -> Refl",
     'shiftSubst': f"{n} i c le s ({V} x) = shiftSubstVar{Y} i c le s (tri x c) (dich x i)",
     'shiftInst': f"{n} j c le t ({V} x) = shiftInstVar{Y} j c le t (tri x j)",
     'substSubst': f"{n} j c le s t ({V} x) = substSubstVar{Y} j c le s t (tri x j)",
    }[fam]
def chain(calls, indent=1):
    if not calls: return "Refl"
    out=""
    for k,cl in enumerate(calls):
        pad="    "*(indent+k-1) if k>0 else ""
        out+= (("\n"+"    "*(indent+k-1)+"    Refl -> ") if k>0 else "") + f"case {cl} of"
    out+="\n"+"    "*(indent+len(calls)-1)+"    Refl -> Refl"
    return out
def gen_eq(fam, sort, ctor, fields):
    n=lname(fam,sort)
    names=[]; calls=[]; anyb=False
    for idx,(fs,b) in enumerate(fields):
        if fs in ('N','K','Tags'): names.append('_'); continue
        v=f"a{idx}"; names.append(v)
        calls.append(call(fam,fs,v,b))
        anyb = anyb or b
    pat=f"({ctor} {' '.join(names)})" if names else ctor
    if not calls:
        return f"{n} {WILD[fam]} {pat} = Refl"
    pre = PREFIX[fam] if anyb else []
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
        'shiftShift':"forall (i :: Nat) (c :: Nat).\n    Le i c ->\n    foreach (t :: Repl) ->\n    shiftRepl (Succ c) (shiftRepl i t) :~: shiftRepl i (shiftRepl c t)",
        'shiftSubst':"foreach (i :: Nat) (c :: Nat) ->\n    Le i c ->\n    foreach (s :: Repl) (t :: Repl) ->\n    substRepl (Succ c) (shiftRepl i s) (shiftRepl i t) :~: shiftRepl i (substRepl c s t)",
        'shiftInst':"foreach (j :: Nat) (c :: Nat) ->\n    Le j c ->\n    foreach (t :: Repl) (b :: Repl) ->\n    shiftRepl c (substRepl j t b) :~: substRepl j (shiftRepl c t) (shiftRepl (Succ c) b)",
        'substSubst':"foreach (j :: Nat) (c :: Nat) ->\n    Le j c ->\n    foreach (s :: Repl) (t :: Repl) (b :: Repl) ->\n    substRepl c s (substRepl j t b) :~: substRepl j (substRepl c s t) (substRepl (Succ c) (shiftRepl j s) b)"}[fam]
    out.append(f"-- | '{lname(fam,'Ty')}' for each replacement.")
    out.append(f"{n} ::\n    {rs}" if '\n' in rs or len(rs)>80 else f"{n} :: {rs}")
    out.append(f"{n} {HEAD[fam]} (Repl a0 a1 a2) = "+chain([call(fam,'Ty','a0',False),call(fam,'Co','a1',False),call(fam,'E','a2',False)]))
    out.append("")
FAMILIES = "\n".join(out)

SORTSV = {'Ty':('shiftTy','substTy','TVar','substVar'),
         'Co':('shiftCo','substCo','CoVar','substCoVar'),
         'E':('shiftE','substE','EVar','substEVar')}
T = r'''
{- | The variable case of 'shiftSubst@Y@'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftSubstVar@Y@ ::
    forall (x :: Nat).
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) ->
    Tri x c ->
    Dich x i ->
    @VF@ (shiftRepl i s) (thick (Succ c) (shiftVar i x)) :~: @SH@ i (@VF@ s (thick c x))
shiftSubstVar@Y@ _ _ _ _ (TriLt xc) (Below xi) = case thickLt xc of
    Refl -> case shiftVarLt xi of
        Refl -> case thickLt (ltSuccR xc) of
            Refl -> Refl
shiftSubstVar@Y@ _ _ _ _ (TriLt xc) (AtOrAbove ix) = case thickLt xc of
    Refl -> case shiftVarGe ix of
        Refl -> case thickLt (LtSucc xc) of
            Refl -> Refl
shiftSubstVar@Y@ _ c le s TriEq _ = case thickEq c of
    Refl -> case shiftVarGe le of
        Refl -> case thickEq (Succ c) of
            Refl -> case s of
                Repl _ _ _ -> Refl
shiftSubstVar@Y@ _ _ le _ (TriGt _ cy) _ = case thickGt cy of
    Refl -> case shiftVarGe (leTrans le cy) of
        Refl -> case shiftVarGe (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (LeSucc cy) of
                Refl -> Refl

{- | The variable case of 'shiftInst@Y@'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftInstVar@Y@ ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) ->
    Tri x j ->
    @SH@ c (@VF@ t (thick j x)) :~: @VF@ (shiftRepl c t) (thick j (shiftVar (Succ c) x))
shiftInstVar@Y@ _ _ le _ (TriLt xj) = case thickLt xj of
    Refl -> case shiftVarLt (ltLeTrans xj le) of
        Refl -> case shiftVarLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVar@Y@ j _ le t TriEq = case thickEq j of
    Refl -> case shiftVarLt (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
shiftInstVar@Y@ _ c _ _ (TriGt y jy) = case thickGt jy of
    Refl -> case thickGt (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

{- | The variable case of 'substSubst@Y@'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
substSubstVar@Y@ ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Tri x j ->
    @SU@ c s (@VF@ t (thick j x))
        :~: @SU@ j (substRepl c s t) (@VF@ (shiftRepl j s) (thick (Succ c) x))
substSubstVar@Y@ _ _ le _ _ (TriLt xj) = case thickLt xj of
    Refl -> case thickLt (ltLeTrans xj le) of
        Refl -> case thickLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVar@Y@ j _ le _ t TriEq = case thickEq j of
    Refl -> case thickLt (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
substSubstVar@Y@ j c le s t (TriGt y jy) = case thickGt jy of
    Refl -> substSubstAbove@Y@ j c le s t jy (tri y c)

{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVar@Y@'. The variable
@y@ is erased here.
-}
substSubstAbove@Y@ ::
    forall (y :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Le j y ->
    Tri y c ->
    @SU@ c s (@V@ y)
        :~: @SU@ j (substRepl c s t) (@VF@ (shiftRepl j s) (thick (Succ c) (Succ y)))
substSubstAbove@Y@ _ _ _ _ _ jy (TriLt yc) = case thickLt yc of
    Refl -> case thickLt (LtSucc yc) of
        Refl -> case thickGt jy of
            Refl -> Refl
substSubstAbove@Y@ j c _ s t _ TriEq = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case s of
            Repl s0 s1 s2 -> case substShift@Y@ j (substRepl c (Repl s0 s1 s2) t) @PROJ@ of
                Refl -> Refl
substSubstAbove@Y@ _ _ le _ _ _ (TriGt _ cz) = case thickGt cz of
    Refl -> case thickGt (LeSucc cz) of
        Refl -> case thickGt (leTrans le cz) of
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
[Variable lemmas by comparison] in "DHCore.Arith" and Note [Erased variables
in variable lemmas] in "DHCore.Lemmas".

scripts/gen-dep-lemmas.py generates this module from a table of the
constructors.
-}
module DHCore.Dep.Lemmas (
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
import DHCore.Lemmas (shiftVarShiftVar, thickShiftVar)
import DHCore.Type (shiftVar, thick)
import DHCore.Typing (Lt (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

'''
print(HEADER + FAMILIES + "\n" + VARS)
