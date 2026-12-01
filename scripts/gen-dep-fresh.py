#!/usr/bin/env python3
"""Generate src/DHCore/Dep/Fresh.hs: the judgment that a variable does not
occur free, for the types, coercions and expressions of the second kernel,
and its lemmas.

The constructor table (CTORS) must follow the datatypes of DHCore.Dep.Syntax.

Usage: scripts/gen-dep-fresh.py > src/DHCore/Dep/Fresh.hs
       scripts/gen-dep-fresh.py eq > src/DHCore/Dep/Eq.hs
       then run fourmolu on the files.
"""
SORTS = {'Ty': ('shiftTy', 'substTy', 'TVar', 'substVar', 'Ty'),
         'Co': ('shiftCo', 'substCo', 'CoVar', 'substCoVar', 'Co'),
         'E': ('shiftE', 'substE', 'EVar', 'substEVar', 'Expr')}
NOVAR_SORTS = {'RCo': ('shiftRCo', 'substRCo', 'RCo'),
               'RArg': ('shiftRArg', 'substRArg', 'RArg')}
LISTS = {'Tys': ('Ty', 'shiftTys', 'substTys', 'List Ty'),
         'Cos': ('Co', 'shiftCos', 'substCos', 'List Co'),
         'RArgs': ('RArg', 'shiftRArgs', 'substRArgs', 'List RArg'),
         'Es': ('E', 'shiftEs', 'substEs', 'List Expr')}
CTORS = {
 'Ty': [('TArr', [('Ty', 0), ('Ty', 0)]), ('TAll', [('K', 0), ('Ty', 1)]), ('TPi', [('Ty', 0), ('Ty', 1)]),
        ('TCoArr', [('Ty', 0), ('Ty', 0), ('Ty', 1)]), ('TCon', [('N', 0), ('Tys', 0)]), ('TPro', [('N', 0), ('N', 0), ('Tys', 0)]),
        ('TTm', [('E', 0)])],
 'Co': [('CoRefl', [('Ty', 0)]), ('CoSym', [('Co', 0)]), ('CoTrans', [('Co', 0), ('Co', 0)]), ('CoCon', [('N', 0), ('Cos', 0)]),
        ('CoPro', [('N', 0), ('N', 0), ('Cos', 0)]), ('CoStep', [('E', 0), ('E', 0)]), ('CoNth', [('N', 0), ('Co', 0)]),
        ('CoField', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0), ('Es', 0), ('Co', 0)]), ('CoCall', [('E', 0), ('Cos', 0)]),
        ('CoFieldR', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0), ('Es', 0), ('RCo', 0)]), ('CoCoArrL', [('RCo', 0)]), ('CoCoArrR', [('RCo', 0)])],
 'RCo': [('RCoRefl', [('Ty', 0)]), ('RCoSym', [('RCo', 0)]), ('RCoTrans', [('RCo', 0), ('RCo', 0)]),
         ('RCoSub', [('Co', 0)]), ('RCoNew', [('N', 0), ('Tys', 0)]), ('RCoArr', [('RCo', 0), ('RCo', 0)]),
         ('RCoAll', [('K', 0), ('RCo', 1)]), ('RCoPi', [('Ty', 0), ('RCo', 1)]), ('RCoCon', [('N', 0), ('RArgs', 0)]),
         ('RCoDom', [('RCo', 0)]), ('RCoCod', [('RCo', 0)]), ('RCoInst', [('RCo', 0), ('Ty', 0)]),
         ('RCoPiDom', [('RCo', 0)]), ('RCoInstR', [('RCo', 0), ('E', 0)]), ('RCoCoInst', [('RCo', 0), ('Co', 0)]),
         ('RCoField', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0), ('Es', 0), ('RCo', 0)])],
 'RArg': [('RANom', [('Co', 0)]), ('RARep', [('RCo', 0)]), ('RAPhant', [('Ty', 0), ('Ty', 0)])],
 'E': [('ELam', [('Ty', 0), ('E', 1)]), ('ELamR', [('Ty', 0), ('E', 1)]), ('EApp', [('E', 0), ('E', 0)]), ('ETLam', [('K', 0), ('E', 1)]),
       ('ETApp', [('E', 0), ('Ty', 0)]), ('ECoLam', [('Ty', 0), ('Ty', 0), ('E', 1)]), ('ECoApp', [('E', 0), ('Co', 0)]),
       ('ECast', [('E', 0), ('Co', 0)]), ('ECastR', [('E', 0), ('RCo', 0)]), ('ECon', [('N', 0), ('N', 0), ('Tys', 0), ('Tags', 0), ('Tys', 0), ('Cos', 0), ('Es', 0)]), ('ECase', [('E', 0), ('Ty', 0), ('Es', 0)]),
       ('ECaseR', [('Ty', 0), ('E', 0), ('Co', 0), ('Ty', 0), ('Es', 0)]), ('ELet', [('Ty', 0), ('E', 0), ('E', 1)]), ('EFix', [('Ty', 0), ('E', 1)]),
       ('ETy', [('Ty', 0)]), ('EAbsurd', [('Ty', 0), ('Co', 0)])],
}
ALL = ['Ty', 'Tys', 'Co', 'Cos', 'RCo', 'RArg', 'RArgs', 'E', 'Es']
TYPE = {'Ty': 'Ty', 'Co': 'Co', 'RCo': 'RCo', 'RArg': 'RArg', 'E': 'Expr', 'Tys': 'List Ty', 'Cos': 'List Co', 'RArgs': 'List RArg', 'Es': 'List Expr'}
def fn(sort, op):
    if sort in SORTS: return SORTS[sort][0 if op == 'shift' else 1]
    if sort in NOVAR_SORTS: return NOVAR_SORTS[sort][0 if op == 'shift' else 1]
    return LISTS[sort][1 if op == 'shift' else 2]
PFX = {'Ty': 'FTy', 'Co': 'FCo', 'RCo': 'FRCo', 'RArg': 'FRArg', 'E': 'FE'}
HEADER = r"""{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The judgment that a variable does not occur free, for the types,
coercions and expressions of the second kernel. The rules 'TyLam' and
'TyLet' of "DHCore.Dep.Typing" use it: in slice 1b a variable of an index
datatype type can occur in a type, and the body type of an ordinary
function must not mention its binder. The substitution lemma keeps this
side condition with 'freshSubstTy'.

scripts/gen-dep-fresh.py generates this module from a table of the
constructors.
-}
module DHCore.Dep.Fresh where

import DHCore.Dep.Syntax
import DHCore.Type (shiftVar (..), thick (..), thickSucc (..))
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

-- | Irreflexivity of 'Lt'.
ltIrrefl :: Lt x x -> a
ltIrrefl (LtSucc p) = ltIrrefl p

-- | Irreflexivity of 'Neq'.
neqIrrefl :: Neq x x -> a
neqIrrefl (NeqLt p) = ltIrrefl p
neqIrrefl (NeqGt p) = ltIrrefl p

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

-- | Decide whether two variables are different.
neqDec :: foreach (x :: Nat) (y :: Nat) -> Maybe (Neq x y)
neqDec Zero Zero = Nothing
neqDec Zero (Succ _) = Just (NeqGt LtZero)
neqDec (Succ _) Zero = Just (NeqLt LtZero)
neqDec (Succ x) (Succ y) = case neqDec x y of
    Just (NeqLt p) -> Just (NeqLt (LtSucc p))
    Just (NeqGt p) -> Just (NeqGt (LtSucc p))
    Nothing -> Nothing

-- | Two different variables, one level down.
neqPred :: Neq (Succ x) (Succ y) -> Neq x y
neqPred (NeqLt (LtSucc p)) = NeqLt p
neqPred (NeqGt (LtSucc p)) = NeqGt p

{- | The result of 'thick' at a variable different from @x@: the substituted
variable, or a variable different from @x@.
-}
type ThickNeq :: Nat -> Maybe Nat -> Type
data ThickNeq x r where
    TNNothing :: ThickNeq x Nothing
    TNJust :: Neq x z -> ThickNeq x (Just z)

-- | 'thickSucc' never gives the variable zero.
thickNeqZero :: foreach (r :: Maybe Nat) -> ThickNeq Zero (thickSucc r)
thickNeqZero Nothing = TNNothing
thickNeqZero (Just _) = TNJust (NeqGt LtZero)

-- | 'ThickNeq' one level up.
thickNeqSucc :: ThickNeq x r -> ThickNeq (Succ x) (thickSucc r)
thickNeqSucc TNNothing = TNNothing
thickNeqSucc (TNJust (NeqLt p)) = TNJust (NeqLt (LtSucc p))
thickNeqSucc (TNJust (NeqGt p)) = TNJust (NeqGt (LtSucc p))

-- | A substitution at @c@ above @x@ keeps a variable different from @x@.
thickNeq :: forall x. foreach (c :: Nat) (y :: Nat) -> Lt x c -> Neq x y -> ThickNeq x (thick c y)
thickNeq Zero _ lt _ = case lt of {}
thickNeq (Succ _) Zero _ n = TNJust n
thickNeq (Succ c) (Succ y) LtZero _ = thickNeqZero (thick c y)
thickNeq (Succ c) (Succ y) (LtSucc lt) n = thickNeqSucc (thickNeq c y lt (neqPred n))

-- | The replacements of a substitution do not mention the variable @x@.
type FreshRepl :: Nat -> Repl -> Type
data FreshRepl x s where
    FreshRepl :: FreshTy x t -> FreshCo x k -> FreshE x e -> FreshRepl x ('Repl t k e)

-- | 'freshShiftTy' for replacements, at the cutoff zero.
freshShiftRepl :: FreshRepl x s -> FreshRepl (Succ x) (shiftRepl Zero s)
freshShiftRepl (FreshRepl p q r) = FreshRepl (freshShiftTy Zero p) (freshShiftCo Zero q) (freshShiftE Zero r)

-- | 'freshShiftedTy' for replacements, at the cutoff zero.
freshShiftedRepl :: foreach (s :: Repl) -> FreshRepl Zero (shiftRepl Zero s)
freshShiftedRepl (Repl t k e) = FreshRepl (freshShiftedTy Zero t) (freshShiftedCo Zero k) (freshShiftedE Zero e)

-- | The variable case of 'freshSubstTy'.
freshVarTy :: FreshRepl x s -> ThickNeq x r -> FreshTy x (substVar s r)
freshVarTy (FreshRepl p _ _) TNNothing = p
freshVarTy _ (TNJust n) = FTyVar n

-- | The variable case of 'freshSubstCo'.
freshVarCo :: FreshRepl x s -> ThickNeq x r -> FreshCo x (substCoVar s r)
freshVarCo (FreshRepl _ p _) TNNothing = p
freshVarCo _ (TNJust n) = FCoVar n

-- | The variable case of 'freshSubstE'.
freshVarE :: FreshRepl x s -> ThickNeq x r -> FreshE x (substEVar s r)
freshVarE (FreshRepl _ _ p) TNNothing = p
freshVarE _ (TNJust n) = FEVar n

"""
out = []
# judgment declarations
for sort in ALL:
    J = 'Fresh' + sort
    out.append(f"-- | {'@Fresh'+sort+' x t@: the variable @x@ does not occur free in @t@.' if sort=='Ty' else 'See '+chr(39)+'FreshTy'+chr(39)+'.'}")
    out.append(f"type {J} :: Nat -> {TYPE[sort]} -> Type")
    out.append(f"data {J} x t where")
    if sort in SORTS or sort in NOVAR_SORTS:
        if sort in SORTS:
            V = SORTS[sort][2]
            out.append(f"    {PFX[sort]}Var :: Neq x y -> {J} x ({V} y)")
        for ctor, fields in CTORS[sort]:
            args = []; prem = []
            for k, (fs, b) in enumerate(fields):
                v = f"a{k}"; args.append(v)
                if fs in ('N', 'K', 'Tags'): continue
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
    if sort in SORTS or sort in NOVAR_SORTS:
        if sort in SORTS:
            res.append(varcase)
        for ctor, fields in CTORS[sort]:
            pnames = []; calls = []
            for k, (fs, b) in enumerate(fields):
                if fs in ('N', 'K', 'Tags'): continue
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
    if sort in SORTS or sort in NOVAR_SORTS:
        if sort in SORTS:
            lines.append(f"freshIndep{sort} ({PFX[sort]}Var n) = case neqThick n of\n    Thicked Refl -> Refl")
        for ctor, fields in CTORS[sort]:
            pnames = []; calls = []
            for k, (fs, b) in enumerate(fields):
                if fs in ('N', 'K', 'Tags'): continue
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
    if sort in SORTS or sort in NOVAR_SORTS:
        if sort in SORTS:
            V = SORTS[sort][2]
            out.append(f"freshShifted{sort} c ({V} y) = {PFX[sort]}Var (neqShifted c y)")
        for ctor, fields in CTORS[sort]:
            args = []; calls = []
            for k, (fs, b) in enumerate(fields):
                if fs in ('N', 'K', 'Tags'):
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
# freshSubst: a substitution above x with replacements fresh at x keeps x fresh
for sort in ALL:
    su = fn(sort, 'subst'); X = TYPE[sort]
    out.append(f"-- | {'A substitution above @x@ with replacements that do not mention @x@ keeps @x@ fresh.' if sort=='Ty' else chr(39)+'freshSubstTy'+chr(39)+' for '+X+'.'}")
    out.append(f"freshSubst{sort} :: forall x s. foreach (c :: Nat) (t :: {X}) -> Lt x c -> FreshRepl x s -> Fresh{sort} x t -> Fresh{sort} x ({su} c s t)")
    if sort in SORTS or sort in NOVAR_SORTS:
        if sort in SORTS:
            V = SORTS[sort][2]
            out.append(f"freshSubst{sort} c ({V} y) lt fr ({PFX[sort]}Var n) = freshVar{sort} fr (thickNeq c y lt n)")
        for ctor, fields in CTORS[sort]:
            args = []; pn = []; calls = []
            for k, (fs, b) in enumerate(fields):
                if fs in ('N', 'K', 'Tags'):
                    args.append('_'); continue
                v = f"a{k}"; args.append(v); pn.append(f"p{k}")
                if b:
                    calls.append(f"freshSubst{fs} (Succ c) {v} (LtSucc lt) (freshShiftRepl fr) p{k}")
                else:
                    calls.append(f"freshSubst{fs} c {v} lt fr p{k}")
            out.append(f"freshSubst{sort} c ({ctor} {' '.join(args)}) lt fr ({PFX[sort]}{ctor} {' '.join(pn)}) = {PFX[sort]}{ctor}" + "".join(f" ({cl})" for cl in calls))
    else:
        el = LISTS[sort][0]
        out.append(f"freshSubst{sort} _ [] _ _ {sort}Nil = {sort}Nil")
        out.append(f"freshSubst{sort} c (a : as) lt fr ({sort}Cons p q) = {sort}Cons (freshSubst{el} c a lt fr p) (freshSubst{sort} c as lt fr q)")
    out.append("")
def nest(calls, final, depth=1):
    """Nested matches on Maybe results: each call must give Just."""
    if not calls:
        return final
    ind = '    ' * depth
    call, pat = calls[0]
    return f"case {call} of\n{ind}Just {pat} -> {nest(calls[1:], final, depth + 1)}\n{ind}Nothing -> Nothing"
# freshDec: decide the judgment
for sort in ALL:
    X = TYPE[sort]
    out.append(f"-- | {'Decide whether a variable is fresh.' if sort=='Ty' else chr(39)+'freshDecTy'+chr(39)+' for '+X+'.'}")
    out.append(f"freshDec{sort} :: foreach (x :: Nat) (t :: {X}) -> Maybe (Fresh{sort} x t)")
    if sort in SORTS or sort in NOVAR_SORTS:
        if sort in SORTS:
            V = SORTS[sort][2]
            out.append(f"freshDec{sort} x ({V} y) = " + nest([("neqDec x y", "n")], f"Just ({PFX[sort]}Var n)"))
        for ctor, fields in CTORS[sort]:
            args = []; calls = []; ps = []
            for k, (fs, b) in enumerate(fields):
                if fs in ('N', 'K', 'Tags'):
                    args.append('_'); continue
                args.append(f"a{k}"); ps.append(f"p{k}")
                calls.append((f"freshDec{fs} {'(Succ x)' if b else 'x'} a{k}", f"p{k}"))
            out.append(f"freshDec{sort} x ({ctor} {' '.join(args)}) = " + nest(calls, f"Just ({PFX[sort]}{ctor} {' '.join(ps)})"))
    else:
        el = LISTS[sort][0]
        out.append(f"freshDec{sort} _ [] = Just {sort}Nil")
        out.append(f"freshDec{sort} x (a : as) = " + nest([(f"freshDec{el} x a", "p"), (f"freshDec{sort} x as", "q")], f"Just ({sort}Cons p q)"))
    out.append("")

EQ_HEADER = r"""{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Syntactic equality of the kinds, types, coercions and expressions of the
second kernel, with evidence. The checker of "DHCore.Dep.Check" uses it.

scripts/gen-dep-fresh.py generates this module (argument @eq@) from the
table of the constructors.
-}
module DHCore.Dep.Eq (
    eqKind,
    eqTags,
    eqTy,
    eqTys,
    eqCo,
    eqCos,
    eqRCo,
    eqRArg,
    eqRArgs,
    eqE,
    eqEs,
) where

import DHCore.Dep.Syntax
import DHCore.Type (decEqNat)
import Data.Decision (Dec (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Syntactic equality of kinds.
eqKind :: foreach (a :: Kind) (b :: Kind) -> Maybe (a :~: b)
eqKind KType KType = Just Refl
eqKind (KIdx d1) (KIdx d2) = case decEqNat d1 d2 of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqKind _ _ = Nothing

-- | Syntactic equality of slot tags.
eqTag :: foreach (a :: SlotTag) (b :: SlotTag) -> Maybe (a :~: b)
eqTag TagTy TagTy = Just Refl
eqTag TagCo TagCo = Just Refl
eqTag TagTm TagTm = Just Refl
eqTag _ _ = Nothing

-- | Syntactic equality of slot tag lists.
eqTags :: foreach (a :: List SlotTag) (b :: List SlotTag) -> Maybe (a :~: b)
eqTags [] [] = Just Refl
eqTags (a : as) (b : bs) = case eqTag a b of
    Just Refl -> case eqTags as bs of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTags _ _ = Nothing

"""
def eq_module():
    res = []
    def nest_eq(fields, depth=1):
        if not fields:
            return "Just Refl"
        ind = '    ' * depth
        fs, a, b = fields[0]
        if fs == 'N':
            return f"case decEqNat {a} {b} of\n{ind}Yes Refl -> {nest_eq(fields[1:], depth + 1)}\n{ind}No _ -> Nothing"
        fn = 'eqKind' if fs == 'K' else f"eq{fs}"
        return f"case {fn} {a} {b} of\n{ind}Just Refl -> {nest_eq(fields[1:], depth + 1)}\n{ind}Nothing -> Nothing"
    for sort in ALL:
        X = TYPE[sort]
        res.append(f"-- | {'Syntactic equality of types.' if sort=='Ty' else chr(39)+'eqTy'+chr(39)+' for '+X+'.'}")
        res.append(f"eq{sort} :: foreach (a :: {X}) (b :: {X}) -> Maybe (a :~: b)")
        if sort in SORTS or sort in NOVAR_SORTS:
            if sort in SORTS:
                V = SORTS[sort][2]
                res.append(f"eq{sort} ({V} x) ({V} y) = " + nest_eq([('N', 'x', 'y')]))
            for ctor, fields in CTORS[sort]:
                xs = [f"a{k}" for k in range(len(fields))]; ys = [f"b{k}" for k in range(len(fields))]
                res.append(f"eq{sort} ({ctor} {' '.join(xs)}) ({ctor} {' '.join(ys)}) = " + nest_eq([(fs, xs[k], ys[k]) for k, (fs, _) in enumerate(fields)]))
            res.append(f"eq{sort} _ _ = Nothing")
        else:
            el = LISTS[sort][0]
            res.append(f"eq{sort} [] [] = Just Refl")
            res.append(f"eq{sort} (a : as) (b : bs) = " + nest_eq([(el, 'a', 'b'), (sort, 'as', 'bs')]))
            res.append(f"eq{sort} _ _ = Nothing")
        res.append("")
    return EQ_HEADER + "\n".join(res)
import sys
if sys.argv[1:] == ['eq']:
    print(eq_module())
else:
    print(HEADER + "\n".join(out))
