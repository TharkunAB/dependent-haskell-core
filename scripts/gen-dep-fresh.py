#!/usr/bin/env python3
"""Generate src/DHCore/Dep/Fresh.hs: the judgment that a variable does not
occur free, for the types, coercions and expressions of the second kernel,
and its lemmas.

The constructor table (CTORS) must follow the datatypes of DHCore.Dep.Syntax.

Usage: scripts/gen-dep-fresh.py > src/DHCore/Dep/Fresh.hs
       scripts/gen-dep-fresh.py eq > src/DHCore/Dep/Eq.hs
       then run fourmolu on the files.
"""

from gen_dep_binders import under_binders
from gen_dep_syntax import CTORS, STATIC_FIELDS
SORTS = {'Ty': ('shiftTy', 'substTy', 'TVar', 'substVar', 'Ty'),
         'Co': ('shiftCo', 'substCo', 'CoVar', 'substCoVar', 'Co'),
         'RCo': ('shiftRCo', 'substRCo', 'RCoVar', 'substRCoVar', 'RCo'),
         'E': ('shiftE', 'substE', 'EVar', 'substEVar', 'Expr')}
NOVAR_SORTS = {'K': ('shiftKind', 'substKind', 'Kind'),
               'RArg': ('shiftRArg', 'substRArg', 'RArg')}
LISTS = {'Tys': ('Ty', 'shiftTys', 'substTys', 'List Ty'),
         'Cos': ('Co', 'shiftCos', 'substCos', 'List Co'),
         'RArgs': ('RArg', 'shiftRArgs', 'substRArgs', 'List RArg'),
         'Es': ('E', 'shiftEs', 'substEs', 'List Expr')}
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
import Data.Void (Void)
import Data.List.Thinning.Dependent (shiftVarMonoLtE, thickLtE)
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
    FreshRepl :: FreshTy x t -> FreshRArg x k -> FreshE x e -> FreshRepl x ('Repl t k e)

-- | 'freshShiftTy' for replacements, at the cutoff zero.
freshShiftRepl :: FreshRepl x s -> FreshRepl (Succ x) (shiftRepl Zero s)
freshShiftRepl (FreshRepl p q r) = FreshRepl (freshShiftTy Zero p) (freshShiftRArg Zero q) (freshShiftE Zero r)

-- | 'freshShiftedTy' for replacements, at the cutoff zero.
freshShiftedRepl :: foreach (s :: Repl) -> FreshRepl Zero (shiftRepl Zero s)
freshShiftedRepl (Repl t k e) = FreshRepl (freshShiftedTy Zero t) (freshShiftedRArg Zero k) (freshShiftedE Zero e)

-- | The reflexive fallback for an evidence projection is closed.
freshDummy :: FreshTy x (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))
freshDummy = FTyTAll (FTyTTm FEEMatch) FKKType (FTyTArr (FTyTTm FEEMatch) (FTyVar (NeqGt (LESucc LEZero))) (FTyVar (NeqGt (LESucc LEZero))))

-- | The variable case of 'freshSubstTy'.
freshVarTy :: FreshRepl x s -> ThickNeq x r -> FreshTy x (substVar s r)
freshVarTy (FreshRepl p _ _) TNNothing = p
freshVarTy _ (TNJust n) = FTyVar n

-- | The variable case of 'freshSubstCo'.
freshVarCo :: FreshRepl x s -> ThickNeq x r -> FreshCo x (substCoVar s r)
freshVarCo (FreshRepl _ (FRArgRANom p) _) TNNothing = p
freshVarCo (FreshRepl _ (FRArgRARep _) _) TNNothing = FCoCoRefl freshDummy
freshVarCo (FreshRepl _ (FRArgRAPhant _ _) _) TNNothing = FCoCoRefl freshDummy
freshVarCo _ (TNJust n) = FCoVar n

-- | The variable case of 'freshSubstRCo'.
freshVarRCo :: FreshRepl x s -> ThickNeq x r -> FreshRCo x (substRCoVar s r)
freshVarRCo (FreshRepl _ (FRArgRANom p) _) TNNothing = FRCoRCoSub p
freshVarRCo (FreshRepl _ (FRArgRARep p) _) TNNothing = p
freshVarRCo (FreshRepl _ (FRArgRAPhant _ _) _) TNNothing = FRCoRCoSub (FCoCoRefl freshDummy)
freshVarRCo _ (TNJust n) = FRCoVar n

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
                prem.append(f"Fresh{fs} {under_binders(b)['x']} {v}")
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
# Adjacent cutoffs shift a fresh term to the same syntax.
out.extend(["-- | Two adjacent cutoffs act alike on every other variable.",
            "adjacentShiftVar :: Neq c y -> shiftVar (Succ c) y :~: shiftVar c y",
            "adjacentShiftVar (NeqLt (LESucc LEZero)) = Refl",
            "adjacentShiftVar (NeqLt (LESucc (LESucc p))) = case adjacentShiftVar (NeqLt (LESucc p)) of Refl -> Refl",
            "adjacentShiftVar (NeqGt (LESucc LEZero)) = Refl",
            "adjacentShiftVar (NeqGt (LESucc (LESucc p))) = case adjacentShiftVar (NeqGt (LESucc p)) of Refl -> Refl", ""])
for sort in ALL:
    shift = fn(sort, 'shift')
    out.append("-- | Moving a shift across a fresh position preserves its result.")
    out.append(f"adjacentShift{sort} :: Fresh{sort} c t -> {shift} (Succ c) t :~: {shift} c t")
    if sort in SORTS:
        out.append(f"adjacentShift{sort} ({PFX[sort]}Var neq) = case adjacentShiftVar neq of Refl -> Refl")
    if sort in CTORS:
        for ctor, fields in CTORS[sort]:
            parts = [(fs, f'p{i}') for i, (fs, _) in enumerate(fields) if fs not in STATIC_FIELDS]
            args = ' '.join(v for _, v in parts)
            head = f'({PFX[sort]}{ctor} {args})' if parts else PFX[sort]+ctor
            rhs = 'Refl'
            for fs, v in reversed(parts):
                rhs = f'case adjacentShift{fs} {v} of\n    Refl -> ' + rhs.replace('\n','\n    ')
            out.append(f'adjacentShift{sort} {head} = {rhs}')
    else:
        element = LISTS[sort][0]
        out.append(f'adjacentShift{sort} {sort}Nil = Refl')
        out.append(f'adjacentShift{sort} ({sort}Cons p ps) = case adjacentShift{element} p of\n    Refl -> case adjacentShift{sort} ps of\n        Refl -> Refl')
    out.append('')
# freshShift: FreshX x t -> FreshX (shiftVar c x) (shiftX c t)
for sort in ALL:
    sh = fn(sort, 'shift'); X = TYPE[sort]
    out.append(f"-- | {'A shift keeps freshness.' if sort=='Ty' else chr(39)+'freshShiftTy'+chr(39)+' for '+X+'.'}")
    out.append(f"freshShift{sort} :: forall x t. foreach (c :: Nat) -> Fresh{sort} x t -> Fresh{sort} (shiftVar c x) ({sh} c t)")
    def rhs(fs, b, p):
        return f"freshShift{fs} {under_binders(b)['c']} {p}"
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
                args = under_binders(b)
                calls.append(f"freshIndep{fs} @{args['s']} @{args['sp']} {p}")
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
                calls.append(f"freshShifted{fs} {under_binders(b)['c']} {v}")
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
                args_at_depth = under_binders(b)
                calls.append(f"freshSubst{fs} {args_at_depth['c']} {v} {args_at_depth['lt']} {args_at_depth['fr']} p{k}")
            pat = f"({ctor} {' '.join(args)})" if args else ctor
            ppat = f"({PFX[sort]}{ctor} {' '.join(pn)})" if pn else f"{PFX[sort]}{ctor}"
            out.append(f"freshSubst{sort} c {pat} lt fr {ppat} = {PFX[sort]}{ctor}" + "".join(f" ({cl})" for cl in calls))
    else:
        el = LISTS[sort][0]
        out.append(f"freshSubst{sort} _ [] _ _ {sort}Nil = {sort}Nil")
        out.append(f"freshSubst{sort} c (a : as) lt fr ({sort}Cons p q) = {sort}Cons (freshSubst{el} c a lt fr p) (freshSubst{sort} c as lt fr q)")
    out.append("")
# Boolean freshness gives mkRetFun reducible formation equations. Its decision
# also carries the existing judgment or a refutation of that judgment.
out.extend(r'''
-- | A freshness decision and the evidence for its Boolean result.
data FreshDecision (b :: Bool) (p :: Type) where
    ProvenFresh :: p -> FreshDecision True p
    Mentioned :: (p -> Void) -> FreshDecision False p

-- | Freshness of a variable index.
freshIndex :: Nat -> Nat -> Bool
freshIndex Zero Zero = False
freshIndex Zero (Succ _) = True
freshIndex (Succ _) Zero = True
freshIndex (Succ x) (Succ y) = freshIndex x y

-- | Decide a variable's freshness and retain its Boolean result.
indexDecision :: foreach (x :: Nat) (y :: Nat) -> FreshDecision (freshIndex x y) (Neq x y)
indexDecision Zero Zero = Mentioned neqIrrefl
indexDecision Zero (Succ _) = ProvenFresh (NeqLt ltZeroSucc)
indexDecision (Succ _) Zero = ProvenFresh (NeqGt ltZeroSucc)
indexDecision (Succ x) (Succ y) = case indexDecision x y of
    ProvenFresh (NeqLt p) -> ProvenFresh (NeqLt (LESucc p))
    ProvenFresh (NeqGt p) -> ProvenFresh (NeqGt (LESucc p))
    Mentioned refute -> Mentioned (\q -> refute (neqPred q))

-- | All the children of a constructor must be fresh.
freshBoth :: Bool -> Bool -> Bool
freshBoth False _ = False
freshBoth True b = b
'''.splitlines())

def freshness_rows(sort):
    """List each raw constructor, its retained children, and the proof constructor."""
    if sort not in CTORS:
        element = LISTS[sort][0]
        return [
            ("[]", [], [], sort + "Nil"),
            (":", ["a", "as"], [(element, 0, "a"), (sort, 0, "as")], sort + "Cons"),
        ]
    rows = []
    for ctor, fields in CTORS[sort]:
        args = []
        children = []
        for i, (field_sort, binders) in enumerate(fields):
            if field_sort in STATIC_FIELDS:
                args.append("_")
            else:
                arg = f"a{i}"
                args.append(arg)
                children.append((field_sort, binders, arg))
        rows.append((ctor, args, children, PFX[sort] + ctor))
    return rows


def con_app(constructor, args):
    if constructor == ":":
        return f"({args[0]} : {args[1]})"
    if not args:
        return constructor
    return "(" + " ".join([constructor, *args]) + ")"


for sort in ALL:
    out.append(f"-- | The free-variable test for {TYPE[sort]}.")
    out.append(f"freshFlag{sort} :: Nat -> {TYPE[sort]} -> Bool")
    if sort in SORTS:
        out.append(f"freshFlag{sort} x ({SORTS[sort][2]} y) = freshIndex x y")
    for ctor, args, children, _ in freshness_rows(sort):
        calls = [
            f"freshFlag{child} {under_binders(binders)['x']} {arg}"
            for child, binders, arg in children
        ]
        result = calls[-1] if calls else "True"
        for call in reversed(calls[:-1]):
            result = f"freshBoth ({call}) ({result})"
        index = "x" if calls else "_"
        out.append(f"freshFlag{sort} {index} {con_app(ctor, args)} = {result}")
    out.append("")


for sort in ALL:
    out.append(f"-- | Decide freshness and retain its Boolean result for {TYPE[sort]}.")
    out.append(f"freshDecision{sort} :: foreach (x :: Nat) (t :: {TYPE[sort]}) -> FreshDecision (freshFlag{sort} x t) (Fresh{sort} x t)")
    rows = freshness_rows(sort)
    if sort in SORTS:
        rows.insert(0, (SORTS[sort][2], ["y"], [("Index", 0, "y")], PFX[sort] + "Var"))
    for ctor, args, children, proof in rows:
        names = [f"p{i}" for i in range(len(children))]
        result = "ProvenFresh " + con_app(proof, names)
        for i, (child, binders, arg) in reversed(list(enumerate(children))):
            decide = "indexDecision" if child == "Index" else "freshDecision" + child
            projection = ["_"] * len(children)
            projection[i] = "p"
            result = (
                f"case {decide} {under_binders(binders)['x']} {arg} of\n"
                f"    Mentioned refute -> Mentioned (\\{con_app(proof, projection)} -> refute p)\n"
                f"    ProvenFresh {names[i]} -> " + result.replace("\n", "\n    ")
            )
        index = "x" if children else "_"
        out.append(f"freshDecision{sort} {index} {con_app(ctor, args)} = {result}")
    out.append("")
    out.append(f"-- | Decide whether an index is fresh in {TYPE[sort]}.")
    out.append(f"freshDec{sort} :: foreach (x :: Nat) (t :: {TYPE[sort]}) -> Maybe (Fresh{sort} x t)")
    out.append(f"freshDec{sort} x t = case freshDecision{sort} x t of")
    out.extend(["    ProvenFresh proof -> Just proof", "    Mentioned _ -> Nothing", ""])


# A substitution above x cannot remove occurrences of x from the body.
for sort in ALL:
    out.append(f"-- | Reflect freshness below a substitution cutoff in {TYPE[sort]}.")
    out.append(f"unsubstFresh{sort} :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: {TYPE[sort]}) -> LTNat x c -> Fresh{sort} x ({fn(sort, 'subst')} c s t) -> Fresh{sort} x t")
    if sort in SORTS:
        proof = PFX[sort] + "Var"
        out.extend([
            f"unsubstFresh{sort} x _ _ ({SORTS[sort][2]} y) lt fresh = case Ord.tri x y of",
            f"    Ord.TriLt p -> {proof} (NeqLt p)",
            f"    Ord.TriGt _ eq le -> {proof} (NeqGt (Ord.triGtToLt eq le))",
            f"    Ord.TriEq Refl -> case thickLtE lt of Refl -> case fresh of {proof} n -> neqIrrefl n",
        ])
    for ctor, args, children, proof in freshness_rows(sort):
        names = [f"p{i}" for i in range(len(children))]
        calls = []
        for (child, binders, arg), name in zip(children, names):
            env = under_binders(binders)
            calls.append(f"(unsubstFresh{child} {env['x']} {env['c']} {env['s']} {arg} {env['lt']} {name})")
        indices, order = ("x c s", "lt") if children else ("_ _ _", "_")
        out.append(f"unsubstFresh{sort} {indices} {con_app(ctor, args)} {order} {con_app(proof, names)} = " + " ".join([proof, *calls]))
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
    eqMatchFlag (..),
    eqRetVis (..),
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

import DHCore.Dep.Prim (eqUnliftedRep, eqPrimTy, eqPrimLit)
import DHCore.Dep.PrimCase (eqPrimKeys)
import DHCore.Dep.Syntax
import DHCore.Type (decEqNat)
import Data.Decision (Dec (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Syntactic equality of kinds.
eqKind :: foreach (a :: Kind) (b :: Kind) -> Maybe (a :~: b)
eqKind = eqK

-- | Syntactic equality of literal matchability flags.
eqRetVis :: foreach (a :: RetVis) (b :: RetVis) -> Maybe (a :~: b)
eqRetVis Required Required = Just Refl
eqRetVis Specified Specified = Just Refl
eqRetVis Inferred Inferred = Just Refl
eqRetVis Dictionary Dictionary = Just Refl
eqRetVis _ _ = Nothing

eqMatchFlag :: foreach (a :: MatchFlag) (b :: MatchFlag) -> Maybe (a :~: b)
eqMatchFlag Matchable Matchable = Just Refl
eqMatchFlag Unmatchable Unmatchable = Just Refl
eqMatchFlag _ _ = Nothing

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
eqTag TagPrim TagPrim = Just Refl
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

-- | Declaration scope evidence and its forcing functions.
-- See Note [Bounds of declaration syntax] in DHCore.Dep.Indexed.
module DHCore.Dep.Scoped (
{exports}
) where

import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Sig (Is(..))
import DHCore.Dep.Syntax
import Data.Fin.Dependent (Fin(..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:)(Refl))
import GHC.List (List)

-- | Force a finite variable up to its outermost binder.
positionSize :: Fin n -> Int
positionSize FZ = 1
positionSize (FS i) = 1 + positionSize i

-- | Recover the scoped type of a retained index kind.
indexTypeScope :: ScopedK d n (KTy t) -> ScopedTy d n t
indexTypeScope (I.ImageK (Is k) eq) = scopedIndex k eq

scopedIndex :: foreach (k :: I.Kind (I.Bounds d n)) -> I.forgetK k :~: KTy t -> ScopedTy d n t
scopedIndex (I.KTy t) Refl = I.ImageTy (Is t) Refl
scopedIndex I.KType eq = case eq of {}
scopedIndex (I.KUnboxed _) eq = case eq of {}
scopedIndex (I.KFun _ _ _) eq = case eq of {}
"""


def scoped_module():
    res = []
    exports = ["indexTypeScope"]
    for sort in ALL:
        raw = TYPE[sort]
        indexed = f"I.{raw} s" if sort not in LISTS else f"List (I.{TYPE[LISTS[sort][0]]} s)"
        exports.extend([f"Scoped{sort}", f"checkScoped{sort}", f"scoped{sort}Size"])
        res.extend([
            f"-- | A scoped {raw} together with its raw projection.",
            f"type Scoped{sort} :: Nat -> Nat -> {raw} -> Type",
            f"type Scoped{sort} d n = I.Image{sort} (I.Bounds d n)",
            "",
            f"-- | Check the scope of a raw {raw}.",
            f"checkScoped{sort} :: foreach (d :: Nat) (n :: Nat) (t :: {raw}) -> Maybe (Scoped{sort} d n t)",
            f"checkScoped{sort} = I.elaborate{sort}",
            "",
            f"-- | Force the checked {raw} and its equality proof.",
            f"scoped{sort}Size :: Scoped{sort} d n t -> Int",
            f"scoped{sort}Size (I.Image{sort} (Is t) Refl) = size{sort} t",
            "",
            f"size{sort} :: {indexed} -> Int",
        ])
        if sort in LISTS:
            el = LISTS[sort][0]
            res.append(f"size{sort} [] = 1")
            res.append(f"size{sort} (x : xs) = 1 + size{el} x + size{sort} xs")
        else:
            if sort in SORTS:
                var = SORTS[sort][2]
                res.append(f"size{sort} (I.{var} i) = 1 + positionSize i")
            for ctor, fields in CTORS[sort]:
                args = ["_" if fs in STATIC_FIELDS else f"x{k}" for k, (fs, _) in enumerate(fields)]
                terms = [f"size{fs} x{k}" for k, (fs, _) in enumerate(fields) if fs not in STATIC_FIELDS]
                pat = f"(I.{ctor} {' '.join(args)})" if args else f"I.{ctor}"
                res.append(f"size{sort} {pat} = " + " + ".join(["1", *terms]))
        res.append("")
    return SCOPED_HEADER.replace("{exports}", "\n".join(f"    {e}," for e in exports)) + "\n" + "\n".join(res)


import sys
if sys.argv[1:] == ['eq']:
    print(eq_module())
elif sys.argv[1:] == ['scoped']:
    print(scoped_module())
else:
    print(HEADER + "\n".join(out))
