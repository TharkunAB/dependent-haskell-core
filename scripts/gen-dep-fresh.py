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
NOVAR_SORTS = {'K': ('shiftKind', 'substKind', 'Kind'),
               'RCo': ('shiftRCo', 'substRCo', 'RCo'),
               'RArg': ('shiftRArg', 'substRArg', 'RArg')}
LISTS = {'Tys': ('Ty', 'shiftTys', 'substTys', 'List Ty'),
         'Cos': ('Co', 'shiftCos', 'substCos', 'List Co'),
         'RArgs': ('RArg', 'shiftRArgs', 'substRArgs', 'List RArg'),
         'Es': ('E', 'shiftEs', 'substEs', 'List Expr')}
STATIC_FIELDS = ('N', 'Tags', 'ExistsFlag')
CTORS = {
 'K': [('KType', []), ('KTy', [('Ty', 0)]), ('KFun', [('K', 0), ('K', 1)])],
 'Ty': [('TArr', [('Ty', 0), ('Ty', 0)]), ('TAll', [('K', 0), ('Ty', 1)]), ('TExists', [('ExistsFlag', 0), ('K', 0), ('Ty', 1)]), ('TPi', [('Ty', 0), ('Ty', 1)]),
        ('TCoArr', [('Ty', 0), ('Ty', 0), ('Ty', 1)]), ('TCon', [('N', 0)]), ('TApp', [('Ty', 0), ('Ty', 0)]),
        ('TCast', [('Ty', 0), ('RCo', 0)]), ('TPro', [('N', 0), ('N', 0), ('Tys', 0), ('Tys', 0)]),
        ('TTm', [('E', 0)])],
 'Co': [('CoRefl', [('Ty', 0)]), ('CoSym', [('Co', 0)]), ('CoTrans', [('Co', 0), ('Co', 0)]), ('CoCon', [('N', 0), ('Cos', 0)]),
        ('CoApp', [('Co', 0), ('Co', 0)]), ('CoAppL', [('Co', 0)]), ('CoAppR', [('Co', 0)]),
        ('CoPro', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0)]), ('CoStep', [('E', 0), ('E', 0)]), ('CoNth', [('N', 0), ('Co', 0)]),
        ('CoField', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0), ('Es', 0), ('Co', 0)]), ('CoCall', [('E', 0), ('Cos', 0)]),
        ('CoFieldR', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0), ('Es', 0), ('RCo', 0)]), ('CoCoArrL', [('RCo', 0)]), ('CoCoArrR', [('RCo', 0)]), ('CoAllDom', [('RCo', 0)]),
        ('CoArr', [('Co', 0), ('Co', 0)]), ('CoAll', [('K', 0), ('Co', 1)]), ('CoExists', [('ExistsFlag', 0), ('Co', 0)]), ('CoPi', [('Ty', 0), ('Co', 1)]),
        ('CoPiD', [('Co', 0), ('Co', 1)]), ('CoPiDom', [('Co', 0)]),
        ('CoDom', [('Co', 0)]), ('CoCod', [('Co', 0)]), ('CoInst', [('Co', 0), ('Ty', 0)]), ('CoGRefl', [('Ty', 0), ('Co', 0)])],
 'RCo': [('RCoRefl', [('Ty', 0)]), ('RCoSym', [('RCo', 0)]), ('RCoTrans', [('RCo', 0), ('RCo', 0)]),
         ('RCoSub', [('Co', 0)]), ('RCoNew', [('N', 0), ('Tys', 0)]), ('RCoArr', [('RCo', 0), ('RCo', 0)]),
         ('RCoAll', [('K', 0), ('RCo', 1)]), ('RCoExists', [('ExistsFlag', 0), ('RCo', 0)]), ('RCoPi', [('Ty', 0), ('RCo', 1)]), ('RCoPiD', [('RCo', 0), ('RCo', 1)]), ('RCoCon', [('N', 0), ('RArgs', 0)]),
         ('RCoApp', [('RCo', 0), ('Co', 0)]), ('RCoDom', [('RCo', 0)]), ('RCoCod', [('RCo', 0)]),
         ('RCoInst', [('RCo', 0), ('Ty', 0)]), ('RCoInstK', [('RCo', 0), ('Ty', 0)]), ('RCoInstArr', [('RCo', 0), ('Ty', 0)]),
         ('RCoPiDom', [('RCo', 0)]), ('RCoInstR', [('RCo', 0), ('E', 0)]), ('RCoCoInst', [('RCo', 0), ('Co', 0)]),
         ('RCoField', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0), ('Es', 0), ('RCo', 0)])],
 'RArg': [('RANom', [('Co', 0)]), ('RARep', [('RCo', 0)]), ('RAPhant', [('Ty', 0), ('Ty', 0)])],
 'E': [('ELam', [('Ty', 0), ('E', 1)]), ('ELamR', [('Ty', 0), ('E', 1)]), ('EApp', [('E', 0), ('E', 0)]), ('ETLam', [('K', 0), ('E', 1)]),
       ('ETApp', [('E', 0), ('Ty', 0)]), ('ECoLam', [('Ty', 0), ('Ty', 0), ('E', 1)]), ('EPack', [('Ty', 0), ('Ty', 0), ('E', 0)]), ('ECoApp', [('E', 0), ('Co', 0)]),
       ('ECast', [('E', 0), ('Co', 0)]), ('ECastR', [('E', 0), ('RCo', 0)]), ('ECon', [('N', 0), ('N', 0), ('Tys', 0), ('Tags', 0), ('Tys', 0), ('Cos', 0), ('Es', 0)]), ('ECase', [('E', 0), ('Ty', 0), ('Es', 0)]),
       ('ECaseR', [('Ty', 0), ('E', 0), ('Co', 0), ('Ty', 0), ('Es', 0)]), ('ELet', [('Ty', 0), ('E', 0), ('E', 1)]), ('EFix', [('Ty', 0), ('E', 1)]),
       ('ETy', [('Ty', 0)]), ('EAbsurd', [('Ty', 0), ('Co', 0)])],
}
ALL = ['K', 'Ty', 'Tys', 'Co', 'Cos', 'RCo', 'RArg', 'RArgs', 'E', 'Es']
TYPE = {'K': 'Kind', 'Ty': 'Ty', 'Co': 'Co', 'RCo': 'RCo', 'RArg': 'RArg', 'E': 'Expr', 'Tys': 'List Ty', 'Cos': 'List Co', 'RArgs': 'List RArg', 'Es': 'List Expr'}
def fn(sort, op):
    if sort in SORTS: return SORTS[sort][0 if op == 'shift' else 1]
    if sort in NOVAR_SORTS: return NOVAR_SORTS[sort][0 if op == 'shift' else 1]
    return LISTS[sort][1 if op == 'shift' else 2]
PFX = {'K': 'FK', 'Ty': 'FTy', 'Co': 'FCo', 'RCo': 'FRCo', 'RArg': 'FRArg', 'E': 'FE'}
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
module DHCore.Dep.Fresh (
    module DHCore.Dep.Fresh,
    Neq (..),
) where

import DHCore.Dep.Syntax
import DHCore.Type (maybeSucc (..), shiftVar (..), thick (..))
import Data.Decision (Dec (..), absurd)
import Data.Kind (Type)
import Data.List.Thinning.Dependent (shiftVarMonoLtE)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Order.Dependent (Neq (..), decNeq, invLTSucc, ltZeroSucc)
import qualified Data.Nat.Order.Dependent as Ord
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Irreflexivity of 'Neq', polymorphic in the result type.
neqIrrefl :: Neq x x -> a
neqIrrefl p = absurd (Ord.neqIrrefl p)

-- | A shift keeps two variables different.
neqShift :: foreach (c :: Nat) -> Neq x y -> Neq (shiftVar c x) (shiftVar c y)
neqShift c (NeqLt p) = NeqLt (shiftVarMonoLtE c p)
neqShift c (NeqGt p) = NeqGt (shiftVarMonoLtE c p)

-- | The result of 'thick' at another variable.
type Thicked :: Nat -> Nat -> Type
data Thicked c y where
    Thicked :: thick c y :~: Just z -> Thicked c y

-- | A shift at @c@ moves every variable away from @c@.
neqShifted :: foreach (c :: Nat) (y :: Nat) -> Neq c (shiftVar c y)
neqShifted Zero _ = NeqLt ltZeroSucc
neqShifted (Succ _) Zero = NeqGt ltZeroSucc
neqShifted (Succ c) (Succ y) = case neqShifted c y of
    NeqLt p -> NeqLt (LESucc p)
    NeqGt p -> NeqGt (LESucc p)

-- | 'thick' keeps a variable that is not the cutoff.
neqThick :: Neq c y -> Thicked c y
neqThick (NeqLt (LESucc LEZero)) = Thicked Refl
neqThick (NeqLt (LESucc (LESucc p))) = case neqThick (NeqLt (LESucc p)) of
    Thicked Refl -> Thicked Refl
neqThick (NeqGt (LESucc LEZero)) = Thicked Refl
neqThick (NeqGt (LESucc (LESucc p))) = case neqThick (NeqGt (LESucc p)) of
    Thicked Refl -> Thicked Refl

-- | Decide whether two variables are different.
neqDec :: foreach (x :: Nat) (y :: Nat) -> Maybe (Neq x y)
neqDec x y = case decNeq x y of
    Yes n -> Just n
    No _ -> Nothing

-- | Two different variables, one level down.
neqPred :: Neq (Succ x) (Succ y) -> Neq x y
neqPred (NeqLt p) = NeqLt (invLTSucc p)
neqPred (NeqGt p) = NeqGt (invLTSucc p)

{- | The result of 'thick' at a variable different from @x@: the substituted
variable, or a variable different from @x@.
-}
type ThickNeq :: Nat -> Maybe Nat -> Type
data ThickNeq x r where
    TNNothing :: ThickNeq x Nothing
    TNJust :: Neq x z -> ThickNeq x (Just z)

-- | 'maybeSucc' never gives the variable zero.
thickNeqZero :: foreach (r :: Maybe Nat) -> ThickNeq Zero (maybeSucc r)
thickNeqZero Nothing = TNNothing
thickNeqZero (Just _) = TNJust (NeqLt ltZeroSucc)

-- | 'ThickNeq' one level up.
thickNeqSucc :: ThickNeq x r -> ThickNeq (Succ x) (maybeSucc r)
thickNeqSucc TNNothing = TNNothing
thickNeqSucc (TNJust (NeqLt p)) = TNJust (NeqLt (LESucc p))
thickNeqSucc (TNJust (NeqGt p)) = TNJust (NeqGt (LESucc p))

-- | A substitution at @c@ above @x@ keeps a variable different from @x@.
thickNeq :: forall x. foreach (c :: Nat) (y :: Nat) -> LTNat x c -> Neq x y -> ThickNeq x (thick c y)
thickNeq Zero _ lt _ = case lt of {}
thickNeq (Succ _) Zero _ n = TNJust n
thickNeq (Succ c) (Succ y) (LESucc LEZero) _ = thickNeqZero (thick c y)
thickNeq (Succ c) (Succ y) (LESucc (LESucc lt)) n = thickNeqSucc (thickNeq c y (LESucc lt) (neqPred n))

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
                if fs in STATIC_FIELDS: continue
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
                if fs in STATIC_FIELDS: continue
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
                if fs in STATIC_FIELDS: continue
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
                if fs in STATIC_FIELDS:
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
    out.append(f"freshSubst{sort} :: forall x s. foreach (c :: Nat) (t :: {X}) -> LTNat x c -> FreshRepl x s -> Fresh{sort} x t -> Fresh{sort} x ({su} c s t)")
    if sort in SORTS or sort in NOVAR_SORTS:
        if sort in SORTS:
            V = SORTS[sort][2]
            out.append(f"freshSubst{sort} c ({V} y) lt fr ({PFX[sort]}Var n) = freshVar{sort} fr (thickNeq c y lt n)")
        for ctor, fields in CTORS[sort]:
            args = []; pn = []; calls = []
            for k, (fs, b) in enumerate(fields):
                if fs in STATIC_FIELDS:
                    args.append('_'); continue
                v = f"a{k}"; args.append(v); pn.append(f"p{k}")
                if b:
                    calls.append(f"freshSubst{fs} (Succ c) {v} (LESucc lt) (freshShiftRepl fr) p{k}")
                else:
                    calls.append(f"freshSubst{fs} c {v} lt fr p{k}")
            pat = f"({ctor} {' '.join(args)})" if args else ctor
            ppat = f"({PFX[sort]}{ctor} {' '.join(pn)})" if pn else f"{PFX[sort]}{ctor}"
            out.append(f"freshSubst{sort} c {pat} lt fr {ppat} = {PFX[sort]}{ctor}" + "".join(f" ({cl})" for cl in calls))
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
                if fs in STATIC_FIELDS:
                    args.append('_'); continue
                args.append(f"a{k}"); ps.append(f"p{k}")
                calls.append((f"freshDec{fs} {'(Succ x)' if b else 'x'} a{k}", f"p{k}"))
            pat = f"({ctor} {' '.join(args)})" if args else ctor
            res_con = f"({PFX[sort]}{ctor} {' '.join(ps)})" if ps else f"{PFX[sort]}{ctor}"
            out.append(f"freshDec{sort} x {pat} = " + nest(calls, f"Just {res_con}"))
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
eqKind = eqK

-- | Syntactic equality of existential flags.
eqExistsFlag :: foreach (a :: ExistsFlag) (b :: ExistsFlag) -> Maybe (a :~: b)
eqExistsFlag ExplicitExists ExplicitExists = Just Refl
eqExistsFlag ImplicitExists ImplicitExists = Just Refl
eqExistsFlag _ _ = Nothing

-- | Syntactic equality of slot tags.
eqTag :: foreach (a :: SlotTag) (b :: SlotTag) -> Maybe (a :~: b)
eqTag TagTy TagTy = Just Refl
eqTag TagTyK TagTyK = Just Refl
eqTag TagTyArr TagTyArr = Just Refl
eqTag TagCo TagCo = Just Refl
eqTag TagTm TagTm = Just Refl
eqTag TagRet TagRet = Just Refl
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
                px = f"({ctor} {' '.join(xs)})" if xs else ctor
                py = f"({ctor} {' '.join(ys)})" if ys else ctor
                res.append(f"eq{sort} {px} {py} = " + nest_eq([(fs, xs[k], ys[k]) for k, (fs, _) in enumerate(fields)]))
            res.append(f"eq{sort} _ _ = Nothing")
        else:
            el = LISTS[sort][0]
            res.append(f"eq{sort} [] [] = Just Refl")
            res.append(f"eq{sort} (a : as) (b : bs) = " + nest_eq([(el, 'a', 'b'), (sort, 'as', 'bs')]))
            res.append(f"eq{sort} _ _ = Nothing")
        res.append("")
    return EQ_HEADER + "\n".join(res)
SCOPED_HEADER = r"""{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Scope bounds for the kinds, types, coercions and expressions of the
second kernel. @ScopedTy d n t@ says that every free type or term variable
in @t@ is strictly below @n@ and every free coercion variable is strictly
below @d@.

scripts/gen-dep-fresh.py generates this module (argument @scoped@) from
the table of the constructors.
-}
module DHCore.Dep.Scoped (
    ScopedK (..),
    ScopedTy (..),
    ScopedTys (..),
    ScopedCo (..),
    ScopedCos (..),
    ScopedRCo (..),
    ScopedRArg (..),
    ScopedRArgs (..),
    ScopedE (..),
    ScopedEs (..),
    checkScopedK,
    checkScopedTy,
    checkScopedTys,
    checkScopedCo,
    checkScopedCos,
    checkScopedRCo,
    checkScopedRArg,
    checkScopedRArgs,
    checkScopedE,
    checkScopedEs,
    scopedKSize,
    scopedTySize,
    scopedTysSize,
    scopedCoSize,
    scopedCosSize,
    scopedRCoSize,
    scopedRArgSize,
    scopedRArgsSize,
    scopedESize,
    scopedEsSize,
) where

import DHCore.Arith (LE (..), LTNat, ltZeroSucc)
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | Decide @x < n@.
decLtNat :: foreach (x :: Nat) (n :: Nat) -> Maybe (LTNat x n)
decLtNat _ Zero = Nothing
decLtNat Zero (Succ _) = Just ltZeroSucc
decLtNat (Succ x) (Succ n) = case decLtNat x n of
    Just le -> Just (LESucc le)
    Nothing -> Nothing

-- | Force an order proof.
leSize :: LE a b -> Int
leSize LEZero = 1
leSize (LESucc l) = 1 + leSize l

"""
SPFX = {'K': 'SK', 'Ty': 'STy', 'Co': 'SCo', 'RCo': 'SRCo', 'RArg': 'SRArg', 'E': 'SE'}

def scoped_module():
    res = []
    # 1. Data declarations
    for sort in ALL:
        X = TYPE[sort]
        res.append(f"-- | Scope bound for {X}: type/term variables below @n@, coercion variables below @d@.")
        res.append(f"type Scoped{sort} :: Nat -> Nat -> {X} -> Type")
        res.append(f"data Scoped{sort} d n t where")
        if sort in SORTS or sort in NOVAR_SORTS:
            pf = SPFX[sort]
            if sort in SORTS:
                V = SORTS[sort][2]
                bound = 'd' if sort == 'Co' else 'n'
                res.append(f"    {pf}Var :: LTNat x {bound} -> Scoped{sort} d n ({V} x)")
            for ctor, fields in CTORS[sort]:
                prems = []
                args = []
                for k, (fs, b) in enumerate(fields):
                    v = f"a{k}"
                    args.append(v)
                    if fs in STATIC_FIELDS:
                        continue
                    dd = "(Succ d)" if b else "d"
                    nn = "(Succ n)" if b else "n"
                    prems.append(f"Scoped{fs} {dd} {nn} {v}")
                head = f"({ctor} {' '.join(args)})" if args else ctor
                typ = " -> ".join(prems + [f"Scoped{sort} d n {head}"])
                res.append(f"    {pf}{ctor} :: {typ}")
        else:
            el = LISTS[sort][0]
            res.append(f"    S{sort}Nil :: Scoped{sort} d n []")
            res.append(f"    S{sort}Cons :: Scoped{el} d n a -> Scoped{sort} d n as -> Scoped{sort} d n (a : as)")
        res.append("")

    # 2. Checkers
    def nest_chk(fields, ctor_name, depth=1):
        if not fields:
            return f"Just {ctor_name}"
        ind = '    ' * depth
        fs, v, b, pvar = fields[0]
        dd = "(Succ d)" if b else "d"
        nn = "(Succ n)" if b else "n"
        return f"case checkScoped{fs} {dd} {nn} {v} of\n{ind}Just {pvar} -> {nest_chk(fields[1:], f'({ctor_name} {pvar})', depth + 1)}\n{ind}Nothing -> Nothing"

    for sort in ALL:
        X = TYPE[sort]
        res.append(f"-- | Decide 'Scoped{sort}'.")
        res.append(f"checkScoped{sort} :: foreach (d :: Nat) (n :: Nat) (t :: {X}) -> Maybe (Scoped{sort} d n t)")
        if sort in SORTS or sort in NOVAR_SORTS:
            pf = SPFX[sort]
            if sort in SORTS:
                V = SORTS[sort][2]
                bound = 'd' if sort == 'Co' else 'n'
                res.append(f"checkScoped{sort} d n ({V} x) = case decLtNat x {bound} of")
                res.append(f"    Just lt -> Just ({pf}Var lt)")
                res.append(f"    Nothing -> Nothing")
            for ctor, fields in CTORS[sort]:
                pats = []
                chks = []
                for k, (fs, b) in enumerate(fields):
                    if fs in STATIC_FIELDS:
                        pats.append('_')
                    else:
                        v = f"a{k}"
                        pats.append(v)
                        chks.append((fs, v, b, f"p{k}"))
                px = f"({ctor} {' '.join(pats)})" if pats else ctor
                dpat = 'd' if chks else '_'
                npat = 'n' if chks else '_'
                res.append(f"checkScoped{sort} {dpat} {npat} {px} = " + nest_chk(chks, f"{pf}{ctor}"))
        else:
            el = LISTS[sort][0]
            res.append(f"checkScoped{sort} _ _ [] = Just S{sort}Nil")
            res.append(f"checkScoped{sort} d n (a : as) = " + nest_chk([(el, 'a', 0, 'pa'), (sort, 'as', 0, 'pas')], f"S{sort}Cons"))
        res.append("")

    # 3. Forcers
    for sort in ALL:
        res.append(f"-- | Force a 'Scoped{sort}' derivation.")
        res.append(f"scoped{sort}Size :: Scoped{sort} d n t -> Int")
        if sort in SORTS or sort in NOVAR_SORTS:
            pf = SPFX[sort]
            if sort in SORTS:
                res.append(f"scoped{sort}Size ({pf}Var lt) = 1 + leSize lt")
            for ctor, fields in CTORS[sort]:
                pvs = []
                terms = ["1"]
                for k, (fs, _) in enumerate(fields):
                    if fs in STATIC_FIELDS:
                        continue
                    pv = f"p{k}"
                    pvs.append(pv)
                    terms.append(f"scoped{fs}Size {pv}")
                pat = f"({pf}{ctor} {' '.join(pvs)})" if pvs else f"{pf}{ctor}"
                res.append(f"scoped{sort}Size {pat} = " + " + ".join(terms))
        else:
            el = LISTS[sort][0]
            res.append(f"scoped{sort}Size S{sort}Nil = 1")
            res.append(f"scoped{sort}Size (S{sort}Cons p ps) = 1 + scoped{el}Size p + scoped{sort}Size ps")
        res.append("")

    return SCOPED_HEADER + "\n".join(res)

import sys
if sys.argv[1:] == ['eq']:
    print(eq_module())
elif sys.argv[1:] == ['scoped']:
    print(scoped_module())
else:
    print(HEADER + "\n".join(out))
