#!/usr/bin/env python3
"""Generate src/DHCore/Dep/Fresh.hs: the judgment that a variable does not
occur free, for the types, coercions and expressions of the second kernel,
and its lemmas.

The constructor table (CTORS) must follow the datatypes of DHCore.Dep.Syntax.

Usage: scripts/gen-dep-fresh.py > src/DHCore/Dep/Fresh.hs
       then run fourmolu on the file.
"""
SORTS = {'Ty': ('shiftTy', 'substTy', 'TVar', 'substVar', 'Ty'),
         'Co': ('shiftCo', 'substCo', 'CoVar', 'substCoVar', 'Co'),
         'E': ('shiftE', 'substE', 'EVar', 'substEVar', 'Expr')}
LISTS = {'Tys': ('Ty', 'shiftTys', 'substTys', 'List Ty'),
         'Cos': ('Co', 'shiftCos', 'substCos', 'List Co'),
         'Es': ('E', 'shiftEs', 'substEs', 'List Expr')}
CTORS = {
 'Ty': [('TArr', [('Ty', 0), ('Ty', 0)]), ('TAll', [('K', 0), ('Ty', 1)]), ('TPi', [('Ty', 0), ('Ty', 1)]),
        ('TCoArr', [('Ty', 0), ('Ty', 0), ('Ty', 1)]), ('TCon', [('N', 0), ('Tys', 0)]), ('TPro', [('N', 0), ('N', 0), ('Tys', 0)]),
        ('TTm', [('E', 0)])],
 'Co': [('CoRefl', [('Ty', 0)]), ('CoSym', [('Co', 0)]), ('CoTrans', [('Co', 0), ('Co', 0)]), ('CoCon', [('N', 0), ('Cos', 0)]),
        ('CoPro', [('N', 0), ('N', 0), ('Cos', 0)]), ('CoStep', [('E', 0), ('E', 0)]), ('CoNth', [('N', 0), ('Co', 0)]),
        ('CoField', [('N', 0), ('N', 0), ('Co', 0)])],
 'E': [('ELam', [('Ty', 0), ('E', 1)]), ('ELamR', [('Ty', 0), ('E', 1)]), ('EApp', [('E', 0), ('E', 0)]), ('ETLam', [('K', 0), ('E', 1)]),
       ('ETApp', [('E', 0), ('Ty', 0)]), ('ECoLam', [('Ty', 0), ('Ty', 0), ('E', 1)]), ('ECoApp', [('E', 0), ('Co', 0)]),
       ('ECast', [('E', 0), ('Co', 0)]), ('ECon', [('N', 0), ('N', 0), ('Tys', 0), ('Es', 0)]), ('ECase', [('E', 0), ('Ty', 0), ('Es', 0)]),
       ('ECaseR', [('Ty', 0), ('E', 0), ('Co', 0), ('Ty', 0), ('Es', 0)]), ('ELet', [('Ty', 0), ('E', 0), ('E', 1)]), ('EFix', [('Ty', 0), ('E', 1)]),
       ('ETy', [('Ty', 0)])],
}
ALL = ['Ty', 'Tys', 'Co', 'Cos', 'E', 'Es']
TYPE = {'Ty': 'Ty', 'Co': 'Co', 'E': 'Expr', 'Tys': 'List Ty', 'Cos': 'List Co', 'Es': 'List Expr'}
def fn(sort, op):
    if sort in SORTS: return SORTS[sort][0 if op == 'shift' else 1]
    return LISTS[sort][1 if op == 'shift' else 2]
PFX = {'Ty': 'FTy', 'Co': 'FCo', 'E': 'FE'}
HEADER = r"""{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The judgment that a variable does not occur free, for the types,
coercions and expressions of the second kernel. The rules 'TyLam' and
'TyLet' of "DHCore.Dep.Typing" use it: in slice 1b a variable of an index
datatype type can occur in a type, and the body type of an ordinary
function must not mention its binder.

scripts/gen-dep-fresh.py generates this module from a table of the
constructors.
-}
module DHCore.Dep.Fresh where

import DHCore.Dep.Syntax
import DHCore.Type (shiftVar, thick, thickSucc)
import DHCore.Typing (Lt (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Two different variables.
type Neq :: Nat -> Nat -> Type
data Neq x y where
    NeqLt :: Lt y x -> Neq x y
    NeqGt :: Lt x y -> Neq x y

-- | A shift keeps the order of variables.
ltShift :: foreach (c :: Nat) -> Lt a b -> Lt (shiftVar c a) (shiftVar c b)
ltShift Zero p = LtSucc p
ltShift (Succ _) LtZero = LtZero
ltShift (Succ c) (LtSucc p) = LtSucc (ltShift c p)

-- | A shift keeps two variables different.
neqShift :: foreach (c :: Nat) -> Neq x y -> Neq (shiftVar c x) (shiftVar c y)
neqShift c (NeqLt p) = NeqLt (ltShift c p)
neqShift c (NeqGt p) = NeqGt (ltShift c p)

-- | The result of 'thick' at another variable.
type Thicked :: Nat -> Nat -> Type
data Thicked c y where
    Thicked :: thick c y :~: Just z -> Thicked c y

-- | A shift at @c@ moves every variable away from @c@.
neqShifted :: foreach (c :: Nat) (y :: Nat) -> Neq c (shiftVar c y)
neqShifted Zero _ = NeqGt LtZero
neqShifted (Succ _) Zero = NeqLt LtZero
neqShifted (Succ c) (Succ y) = case neqShifted c y of
    NeqLt p -> NeqLt (LtSucc p)
    NeqGt p -> NeqGt (LtSucc p)

-- | 'thick' keeps a variable that is not the cutoff.
neqThick :: Neq c y -> Thicked c y
neqThick (NeqLt LtZero) = Thicked Refl
neqThick (NeqLt (LtSucc p)) = case neqThick (NeqLt p) of
    Thicked Refl -> Thicked Refl
neqThick (NeqGt LtZero) = Thicked Refl
neqThick (NeqGt (LtSucc p)) = case neqThick (NeqGt p) of
    Thicked Refl -> Thicked Refl

"""
out = []
# judgment declarations
for sort in ALL:
    J = 'Fresh' + sort
    out.append(f"-- | {'@Fresh'+sort+' x t@: the variable @x@ does not occur free in @t@.' if sort=='Ty' else 'See '+chr(39)+'FreshTy'+chr(39)+'.'}")
    out.append(f"type {J} :: Nat -> {TYPE[sort]} -> Type")
    out.append(f"data {J} x t where")
    if sort in SORTS:
        V = SORTS[sort][2]
        out.append(f"    {PFX[sort]}Var :: Neq x y -> {J} x ({V} y)")
        for ctor, fields in CTORS[sort]:
            args = []; prem = []
            for k, (fs, b) in enumerate(fields):
                v = f"a{k}"; args.append(v)
                if fs in ('N', 'K'): continue
                prem.append(f"Fresh{fs} {'(Succ x)' if b else 'x'} {v}")
            pat = f"({ctor} {' '.join(args)})" if args else ctor
            out.append(f"    {PFX[sort]}{ctor} :: " + " -> ".join(prem + [f"{J} x {pat}"]))
    else:
        el = LISTS[sort][0]
        out.append(f"    {sort}Nil :: {J} x []")
        out.append(f"    {sort}Cons :: Fresh{el} x a -> {J} x as -> {J} x (a : as)")
    out.append("")
def eqs(lemma, sort, rhs_of, head, varcase):
    """Generate the equations of a derivation-directed lemma."""
    res = []
    if sort in SORTS:
        res.append(varcase)
        for ctor, fields in CTORS[sort]:
            pnames = []; calls = []
            for k, (fs, b) in enumerate(fields):
                if fs in ('N', 'K'): continue
                p = f"p{k}"; pnames.append(p); calls.append(rhs_of(fs, b, p))
            pat = f"({PFX[sort]}{ctor} {' '.join(pnames)})" if pnames else f"{PFX[sort]}{ctor}"
            res.append(f"{lemma}{sort} {head} {pat} = " + (f"{PFX[sort]}{ctor} " + " ".join(f"({c})" for c in calls) if calls else f"{PFX[sort]}{ctor}"))
    else:
        el = LISTS[sort][0]
        res.append(f"{lemma}{sort} {head} {sort}Nil = {sort}Nil")
        res.append(f"{lemma}{sort} {head} ({sort}Cons p q) = {sort}Cons ({rhs_of(el, 0, 'p')}) ({rhs_of(sort, 0, 'q')})")
    return res
# freshShift: FreshX x t -> FreshX (shiftVar c x) (shiftX c t)
for sort in ALL:
    sh = fn(sort, 'shift'); X = TYPE[sort]
    out.append(f"-- | {'A shift keeps freshness.' if sort=='Ty' else chr(39)+'freshShiftTy'+chr(39)+' for '+X+'.'}")
    out.append(f"freshShift{sort} :: forall x t. foreach (c :: Nat) -> Fresh{sort} x t -> Fresh{sort} (shiftVar c x) ({sh} c t)")
    def rhs(fs, b, p):
        return f"freshShift{fs} {'(Succ c)' if b else 'c'} {p}"
    vc = f"freshShift{sort} c ({PFX[sort]}Var n) = {PFX[sort]}Var (neqShift c n)" if sort in SORTS else ""
    out += eqs('freshShift', sort, rhs, 'c', vc)
    out.append("")
# freshIndep: FreshX c t -> substX c s t :~: substX c s' t
for sort in ALL:
    su = fn(sort, 'subst'); X = TYPE[sort]
    out.append(f"-- | {'A substitution at a fresh variable does not depend on the replacements.' if sort=='Ty' else chr(39)+'freshIndepTy'+chr(39)+' for '+X+'.'}")
    out.append(f"freshIndep{sort} :: forall s s' c t. Fresh{sort} c t -> {su} c s t :~: {su} c s' t")
    lines = []
    if sort in SORTS:
        V = SORTS[sort][2]
        lines.append(f"freshIndep{sort} ({PFX[sort]}Var n) = case neqThick n of\n    Thicked Refl -> Refl")
        for ctor, fields in CTORS[sort]:
            pnames = []; calls = []
            for k, (fs, b) in enumerate(fields):
                if fs in ('N', 'K'): continue
                p = f"p{k}"; pnames.append(p)
                calls.append(f"freshIndep{fs} @{'(shiftRepl Zero s)' if b else 's'} @{chr(40)+'shiftRepl Zero s'+chr(39)+chr(41) if b else 's'+chr(39)} {p}")
            pat = f"({PFX[sort]}{ctor} {' '.join(pnames)})" if pnames else f"{PFX[sort]}{ctor}"
            if not calls:
                lines.append(f"freshIndep{sort} {pat} = Refl"); continue
            body = ""
            for i, cl in enumerate(calls):
                body += ("" if i == 0 else "\n" + "    " * i + "Refl -> ") + f"case {cl} of"
            body += "\n" + "    " * len(calls) + "Refl -> Refl"
            lines.append(f"freshIndep{sort} {pat} = {body}")
    else:
        el = LISTS[sort][0]
        lines.append(f"freshIndep{sort} {sort}Nil = Refl")
        lines.append(f"freshIndep{sort} ({sort}Cons p q) = case freshIndep{el} @s @s' p of\n    Refl -> case freshIndep{sort} @s @s' q of\n        Refl -> Refl")
    out += lines
    out.append("")

# freshShifted: FreshX c (shiftX c t), by recursion on the retained t
for sort in ALL:
    sh = fn(sort, 'shift'); X = TYPE[sort]
    out.append(f"-- | {'A shift at @c@ leaves the variable @c@ fresh.' if sort=='Ty' else chr(39)+'freshShiftedTy'+chr(39)+' for '+X+'.'}")
    out.append(f"freshShifted{sort} :: foreach (c :: Nat) (t :: {X}) -> Fresh{sort} c ({sh} c t)")
    if sort in SORTS:
        V = SORTS[sort][2]
        out.append(f"freshShifted{sort} c ({V} y) = {PFX[sort]}Var (neqShifted c y)")
        for ctor, fields in CTORS[sort]:
            args = []; calls = []
            for k, (fs, b) in enumerate(fields):
                if fs in ('N', 'K'):
                    args.append('_'); continue
                v = f"a{k}"; args.append(v)
                calls.append(f"freshShifted{fs} {'(Succ c)' if b else 'c'} {v}")
            pat = f"({ctor} {' '.join(args)})" if args else ctor
            out.append(f"freshShifted{sort} c {pat} = {PFX[sort]}{ctor}" + "".join(f" ({cl})" for cl in calls))
    else:
        el = LISTS[sort][0]
        out.append(f"freshShifted{sort} _ [] = {sort}Nil")
        out.append(f"freshShifted{sort} c (a : as) = {sort}Cons (freshShifted{el} c a) (freshShifted{sort} c as)")
    out.append("")
print(HEADER + "\n".join(out))
