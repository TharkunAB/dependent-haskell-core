#!/usr/bin/env python3
"""Generate src/DHCore/Dep/Untyped.hs: the erased terms of the consistency
proof of the second kernel, their shift and substitution functions, and the
commutation lemmas of "DHCore.Lemmas" for them.

Each lemma family has one equation for each constructor, and the equation
follows from the fields and from the binders. The constructor table (CTORS)
is the definition of the datatype.

Usage: scripts/gen-dep-untyped.py > src/DHCore/Dep/Untyped.hs
       then run fourmolu on the file.
"""
# Fields: 'N' (a number), 'U' (a term), 'B' (a term under a binder), 'Us' (a list).
CTORS = [
    ('ULam', ['B'], "A lambda: a term, type or coercion lambda. The body binds index 0."),
    ('UApp', ['U', 'U'], "An application to a term, a type or a coercion."),
    ('UCon', ['N', 'N', 'Us'], "A constructor: the datatype, the constructor and the arguments\n      (existential types, a constant for each equation, and fields)."),
    ('UNode', ['N', 'N', 'Us'], "A former that is not a redex: a tag, a datatype and the arguments.\n      See Note [Erased terms] in \"DHCore.Dep.Erase\"."),
    ('UBind', ['B'], "A binder that is not a lambda (the body of a type former)."),
    ('UCase', ['U', 'Us'], "An ordinary match."),
    ('UCaseR', ['U', 'Us'], "A retained match: an alternative also gets a constant."),
    ('UFix', ['B'], "A fixed point. The body binds index 0."),
]


def pats(fields):
    names = []
    for k, f in enumerate(fields):
        names.append('_' if f == 'N' else f"a{k}")
    return names


def con_pat(c, fields, names=None):
    names = names or pats(fields)
    return f"({c} {' '.join(names)})"


def defs():
    out = []
    out.append("""-- | Erased terms. See Note [Erased terms] in "DHCore.Dep.Erase".
data U
    = -- | A variable.
      UVar Nat""")
    for c, fs, doc in CTORS:
        ty = ' '.join({'N': 'Nat', 'U': 'U', 'B': 'U', 'Us': '(List U)'}[f] for f in fs)
        out.append(f"    | {{- | {doc}\n      -}}\n      {c} {ty}")
    out.append("    deriving (Eq, Show)\n")
    # shiftU
    out.append("-- | Make a gap for a new variable at position @c@.")
    out.append("shiftU :: Nat -> U -> U")
    out.append("shiftU c (UVar x) = UVar (shiftVar c x)")
    for c, fs, _ in CTORS:
        lhs = []
        rhs = []
        for k, f in enumerate(fs):
            v = f"a{k}"
            lhs.append(v)
            rhs.append({'N': v, 'U': f"(shiftU c {v})", 'B': f"(shiftU (Succ c) {v})", 'Us': f"(shiftUs c {v})"}[f])
        out.append(f"shiftU c ({c} {' '.join(lhs)}) = {c} {' '.join(rhs)}")
    out.append("""
-- | 'shiftU' on each term of a list.
shiftUs :: Nat -> List U -> List U
shiftUs _ [] = []
shiftUs c (t : ts) = shiftU c t : shiftUs c ts

-- | The result of a substitution at one variable occurrence.
substVarU :: U -> Maybe Nat -> U
substVarU s Nothing = s
substVarU _ (Just y) = UVar y

{- | Substitute @s@ for the variable at position @c@, and remove @c@ from the
scope.
-}
substU :: Nat -> U -> U -> U
substU c s (UVar x) = substVarU s (thick c x)""")
    for c, fs, _ in CTORS:
        lhs = []
        rhs = []
        for k, f in enumerate(fs):
            v = f"a{k}"
            lhs.append(v)
            rhs.append({'N': v, 'U': f"(substU c s {v})", 'B': f"(substU (Succ c) (shiftU Zero s) {v})", 'Us': f"(substUs c s {v})"}[f])
        out.append(f"substU c s ({c} {' '.join(lhs)}) = {c} {' '.join(rhs)}")
    out.append("""
-- | 'substU' on each term of a list.
substUs :: Nat -> U -> List U -> List U
substUs _ _ [] = []
substUs c s (t : ts) = substU c s t : substUs c s ts

{- | Instantiate the bound variable of a body. A caller of 'substU' and
'substUs' in this module, so that GHC certifies them
(repros/UncalledNotCertified).
-}
instU :: U -> U -> U
instU b a = substU Zero a b
""")
    return "\n".join(out)


HEAD = {'substShift': 'c s', 'shiftShift': 'le', 'shiftSubst': 'i c le s', 'shiftInst': 'j c le t', 'substSubst': 'j c le s t'}
WILD = {'substShift': '_ _', 'shiftShift': '_', 'shiftSubst': '_ _ _ _', 'shiftInst': '_ _ _ _', 'substSubst': '_ _ _ _ _'}
SIG = {
    'substShift': ("foreach (c :: Nat) (s :: U) (t :: {X}) -> {su} c s ({sh} c t) :~: t"),
    'shiftShift': ("forall (i :: Nat) (c :: Nat).\n    Le i c ->\n    foreach (t :: {X}) ->\n    {sh} (Succ c) ({sh} i t) :~: {sh} i ({sh} c t)"),
    'shiftSubst': ("foreach (i :: Nat) (c :: Nat) ->\n    Le i c ->\n    foreach (s :: U) (t :: {X}) ->\n    {su} (Succ c) (shiftU i s) ({sh} i t) :~: {sh} i ({su} c s t)"),
    'shiftInst': ("foreach (j :: Nat) (c :: Nat) ->\n    Le j c ->\n    foreach (t :: U) (b :: {X}) ->\n    {sh} c ({su} j t b) :~: {su} j (shiftU c t) ({sh} (Succ c) b)"),
    'substSubst': ("foreach (j :: Nat) (c :: Nat) ->\n    Le j c ->\n    foreach (s :: U) (t :: U) (b :: {X}) ->\n    {su} c s ({su} j t b) :~: {su} j (substU c s t) ({su} (Succ c) (shiftU j s) b)"),
}
PREFIX = {
    'substShift': [], 'shiftShift': [],
    'shiftSubst': ["shiftShiftU (LeZero :: Le Zero i) s"],
    'shiftInst': ["shiftShiftU (LeZero :: Le Zero c) t"],
    'substSubst': ["shiftSubstU Zero c LeZero s t", "shiftShiftU (LeZero :: Le Zero j) s"],
}
DOC = {
    'substShift': "A substitution at a fresh variable cancels a shift.",
    'shiftShift': "Two shifts commute: for @i <= c@.",
    'shiftSubst': "A shift commutes with a substitution above it: for @i <= c@.",
    'shiftInst': "A shift above a substitution moves into it: for @j <= c@.",
    'substSubst': "Two substitutions commute: for @j <= c@.",
}
VARCASE = {
    'substShift': "substShiftU c _ (UVar x) = case thickShiftVar c x of\n    Refl -> Refl",
    'shiftShift': "shiftShiftU le (UVar x) = case shiftVarShiftVar le x of\n    Refl -> Refl",
    'shiftSubst': "shiftSubstU i c le s (UVar x) = shiftSubstVarU i c le s (tri x c) (dich x i)",
    'shiftInst': "shiftInstU j c le t (UVar x) = shiftInstVarU j c le t (tri x j)",
    'substSubst': "substSubstU j c le s t (UVar x) = substSubstVarU j c le s t (tri x j)",
}


def call(fam, f, v):
    n = fam + ('Us' if f == 'Us' else 'U')
    if f != 'B':
        return f"{n} {HEAD[fam]} {v}"
    return {
        'substShift': f"{n} (Succ c) (shiftU Zero s) {v}",
        'shiftShift': f"{n} (LeSucc le) {v}",
        'shiftSubst': f"{n} (Succ i) (Succ c) (LeSucc le) (shiftU Zero s) {v}",
        'shiftInst': f"{n} (Succ j) (Succ c) (LeSucc le) (shiftU Zero t) {v}",
        'substSubst': f"{n} (Succ j) (Succ c) (LeSucc le) (shiftU Zero s) (shiftU Zero t) {v}",
    }[fam]


def chain(calls):
    if not calls:
        return "Refl"
    out = ""
    for k, cl in enumerate(calls):
        if k == 0:
            out += f"case {cl} of"
        else:
            out += "\n" + "    " * k + f"Refl -> case {cl} of"
    out += "\n" + "    " * len(calls) + "Refl -> Refl"
    return out


def families():
    out = []
    for fam in ['substShift', 'shiftShift', 'shiftSubst', 'shiftInst', 'substSubst']:
        for sort in ['U', 'Us']:
            n = fam + sort
            X = 'U' if sort == 'U' else 'List U'
            sh = 'shiftU' if sort == 'U' else 'shiftUs'
            su = 'substU' if sort == 'U' else 'substUs'
            out.append(f"-- | {DOC[fam]}" if sort == 'U' else f"-- | '{fam}U' on each term of a list.")
            sig = SIG[fam].format(X=X, sh=sh, su=su)
            out.append(f"{n} ::\n    {sig}" if '\n' in sig or len(sig) > 80 else f"{n} :: {sig}")
            if sort == 'U':
                out.append(VARCASE[fam])
                for c, fs, _ in CTORS:
                    names = pats(fs)
                    calls = [call(fam, f, f"a{k}") for k, f in enumerate(fs) if f != 'N']
                    pre = PREFIX[fam] if 'B' in fs else []
                    if not calls:
                        out.append(f"{n} {WILD[fam]} {con_pat(c, fs, names)} = Refl")
                    else:
                        out.append(f"{n} {HEAD[fam]} {con_pat(c, fs, names)} = " + chain(pre + calls))
            else:
                out.append(f"{n} {WILD[fam]} [] = Refl")
                out.append(f"{n} {HEAD[fam]} (x : xs) = " + chain([call(fam, 'U', 'x'), call(fam, 'Us', 'xs')]))
            out.append("")
    return "\n".join(out)


VARS = r'''{- | The variable case of 'shiftSubstU'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftSubstVarU ::
    forall (x :: Nat).
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: U) ->
    Tri x c ->
    Dich x i ->
    substVarU (shiftU i s) (thick (Succ c) (shiftVar i x)) :~: shiftU i (substVarU s (thick c x))
shiftSubstVarU _ _ _ _ (TriLt xc) (Below xi) = case thickLt xc of
    Refl -> case shiftVarLt xi of
        Refl -> case thickLt (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarU _ _ _ _ (TriLt xc) (AtOrAbove ix) = case thickLt xc of
    Refl -> case shiftVarGe ix of
        Refl -> case thickLt (LtSucc xc) of
            Refl -> Refl
shiftSubstVarU _ c le _ TriEq _ = case thickEq c of
    Refl -> case shiftVarGe le of
        Refl -> case thickEq (Succ c) of
            Refl -> Refl
shiftSubstVarU _ _ le _ (TriGt _ cy) _ = case thickGt cy of
    Refl -> case shiftVarGe (leTrans le cy) of
        Refl -> case shiftVarGe (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (LeSucc cy) of
                Refl -> Refl

{- | The variable case of 'shiftInstU'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftInstVarU ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: U) ->
    Tri x j ->
    shiftU c (substVarU t (thick j x)) :~: substVarU (shiftU c t) (thick j (shiftVar (Succ c) x))
shiftInstVarU _ _ le _ (TriLt xj) = case thickLt xj of
    Refl -> case shiftVarLt (ltLeTrans xj le) of
        Refl -> case shiftVarLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarU j _ le _ TriEq = case thickEq j of
    Refl -> case shiftVarLt (leToLtSucc le) of
        Refl -> Refl
shiftInstVarU _ c _ _ (TriGt y jy) = case thickGt jy of
    Refl -> case thickGt (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

{- | The variable case of 'substSubstU'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
substSubstVarU ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: U) (t :: U) ->
    Tri x j ->
    substU c s (substVarU t (thick j x))
        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) x))
substSubstVarU _ _ le _ _ (TriLt xj) = case thickLt xj of
    Refl -> case thickLt (ltLeTrans xj le) of
        Refl -> case thickLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarU j _ le _ _ TriEq = case thickEq j of
    Refl -> case thickLt (leToLtSucc le) of
        Refl -> Refl
substSubstVarU j c le s t (TriGt y jy) = case thickGt jy of
    Refl -> substSubstAboveU j c le s t jy (tri y c)

{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarU'. The variable @y@
is erased here.
-}
substSubstAboveU ::
    forall (y :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: U) (t :: U) ->
    Le j y ->
    Tri y c ->
    substU c s (UVar y)
        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) (Succ y)))
substSubstAboveU _ _ _ _ _ jy (TriLt yc) = case thickLt yc of
    Refl -> case thickLt (LtSucc yc) of
        Refl -> case thickGt jy of
            Refl -> Refl
substSubstAboveU j c _ s t _ TriEq = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case substShiftU j (substU c s t) s of
            Refl -> Refl
substSubstAboveU _ _ le _ _ _ (TriGt _ cz) = case thickGt cz of
    Refl -> case thickGt (LeSucc cz) of
        Refl -> case thickGt (leTrans le cz) of
            Refl -> Refl
'''

OPS = r'''-- | The constant for an erased coercion: the erasure of 'junkTy'.
bullet :: U
bullet = UNode Zero Zero []

-- | Two lists, one after the other.
appendU :: List U -> List U -> List U
appendU [] bs = bs
appendU (a : as) bs = a : appendU as bs

-- | An application to many arguments.
applyU :: U -> List U -> U
applyU f [] = f
applyU f (a : as) = applyU (UApp f a) as

-- | The term at a position of a list, or 'bullet' (written out) when the list is too short.
nthU :: List U -> Nat -> U
nthU [] _ = UNode Zero Zero []
nthU (a : _) Zero = a
nthU (_ : as) (Succ i) = nthU as i

-- | A shift moves into an application to many arguments.
shiftApplyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyU f as) :~: applyU (shiftU c f) (shiftUs c as)
shiftApplyU _ _ [] = Refl
shiftApplyU c f (a : as) = case shiftApplyU c (UApp f a) as of
    Refl -> Refl

-- | A substitution moves into an application to many arguments.
substApplyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyU f as) :~: applyU (substU c s f) (substUs c s as)
substApplyU _ _ _ [] = Refl
substApplyU c s f (a : as) = case substApplyU c s (UApp f a) as of
    Refl -> Refl

-- | A shift moves into a position of a list.
shiftNthU :: foreach (c :: Nat) (as :: List U) (i :: Nat) -> shiftU c (nthU as i) :~: nthU (shiftUs c as) i
shiftNthU _ [] _ = Refl
shiftNthU _ (_ : _) Zero = Refl
shiftNthU c (_ : as) (Succ i) = shiftNthU c as i

-- | A substitution moves into a position of a list.
substNthU :: foreach (c :: Nat) (s :: U) (as :: List U) (i :: Nat) -> substU c s (nthU as i) :~: nthU (substUs c s as) i
substNthU _ _ [] _ = Refl
substNthU _ _ (_ : _) Zero = Refl
substNthU c s (_ : as) (Succ i) = substNthU c s as i

-- | A shift moves into two lists.
shiftAppendU :: foreach (c :: Nat) (as :: List U) (bs :: List U) -> shiftUs c (appendU as bs) :~: appendU (shiftUs c as) (shiftUs c bs)
shiftAppendU _ [] _ = Refl
shiftAppendU c (_ : as) bs = case shiftAppendU c as bs of
    Refl -> Refl

-- | A substitution moves into two lists.
substAppendU :: foreach (c :: Nat) (s :: U) (as :: List U) (bs :: List U) -> substUs c s (appendU as bs) :~: appendU (substUs c s as) (substUs c s bs)
substAppendU _ _ [] _ = Refl
substAppendU c s (_ : as) bs = case substAppendU c s as bs of
    Refl -> Refl

-- | An application to two lists of arguments.
applyAppendU :: foreach (f :: U) (as :: List U) (bs :: List U) -> applyU f (appendU as bs) :~: applyU (applyU f as) bs
applyAppendU _ [] _ = Refl
applyAppendU f (a : as) bs = applyAppendU (UApp f a) as bs

-- | Simultaneous parameter substitution on erased terms, for newtype unfolding.
substParamsU :: List U -> U -> U
substParamsU us (UVar x) = nthU us x
substParamsU us (ULam b) = ULam (substParamsU (UVar Zero : shiftUs Zero us) b)
substParamsU us (UApp f a) = UApp (substParamsU us f) (substParamsU us a)
substParamsU us (UCon d i as) = UCon d i (substParamsUs us as)
substParamsU us (UNode t d as) = UNode t d (substParamsUs us as)
substParamsU us (UBind b) = UBind (substParamsU (UVar Zero : shiftUs Zero us) b)
substParamsU us (UCase s alts) = UCase (substParamsU us s) (substParamsUs us alts)
substParamsU us (UCaseR s alts) = UCaseR (substParamsU us s) (substParamsUs us alts)
substParamsU us (UFix b) = UFix (substParamsU (UVar Zero : shiftUs Zero us) b)

-- | 'substParamsU' on each term of a list.
substParamsUs :: List U -> List U -> List U
substParamsUs _ [] = []
substParamsUs us (a : as) = substParamsU us a : substParamsUs us as

-- | A shift moves into parameter substitution on erased terms.
shiftParamsU :: foreach (c :: Nat) (us :: List U) (u :: U) -> shiftU c (substParamsU us u) :~: substParamsU (shiftUs c us) u
shiftParamsU c us (UVar x) = shiftNthU c us x
shiftParamsU c us (ULam b) = case shiftShiftUs (LeZero :: Le Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
shiftParamsU c us (UApp f a) = case shiftParamsU c us f of
    Refl -> case shiftParamsU c us a of
        Refl -> Refl
shiftParamsU c us (UCon _ _ as) = case shiftParamsUs c us as of
    Refl -> Refl
shiftParamsU c us (UNode _ _ as) = case shiftParamsUs c us as of
    Refl -> Refl
shiftParamsU c us (UBind b) = case shiftShiftUs (LeZero :: Le Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
shiftParamsU c us (UCase s alts) = case shiftParamsU c us s of
    Refl -> case shiftParamsUs c us alts of
        Refl -> Refl
shiftParamsU c us (UCaseR s alts) = case shiftParamsU c us s of
    Refl -> case shiftParamsUs c us alts of
        Refl -> Refl
shiftParamsU c us (UFix b) = case shiftShiftUs (LeZero :: Le Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl

-- | 'shiftParamsU' on each term of a list.
shiftParamsUs :: foreach (c :: Nat) (us :: List U) (as :: List U) -> shiftUs c (substParamsUs us as) :~: substParamsUs (shiftUs c us) as
shiftParamsUs _ _ [] = Refl
shiftParamsUs c us (a : as) = case shiftParamsU c us a of
    Refl -> case shiftParamsUs c us as of
        Refl -> Refl

-- | A substitution moves into parameter substitution on erased terms.
substSubstParamsU :: foreach (c :: Nat) (s :: U) (us :: List U) (u :: U) -> substU c s (substParamsU us u) :~: substParamsU (substUs c s us) u
substSubstParamsU c s us (UVar x) = substNthU c s us x
substSubstParamsU c s us (ULam b) = case shiftSubstUs Zero c LeZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
substSubstParamsU c s us (UApp f a) = case substSubstParamsU c s us f of
    Refl -> case substSubstParamsU c s us a of
        Refl -> Refl
substSubstParamsU c s us (UCon _ _ as) = case substSubstParamsUs c s us as of
    Refl -> Refl
substSubstParamsU c s us (UNode _ _ as) = case substSubstParamsUs c s us as of
    Refl -> Refl
substSubstParamsU c s us (UBind b) = case shiftSubstUs Zero c LeZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
substSubstParamsU c s us (UCase s0 alts) = case substSubstParamsU c s us s0 of
    Refl -> case substSubstParamsUs c s us alts of
        Refl -> Refl
substSubstParamsU c s us (UCaseR s0 alts) = case substSubstParamsU c s us s0 of
    Refl -> case substSubstParamsUs c s us alts of
        Refl -> Refl
substSubstParamsU c s us (UFix b) = case shiftSubstUs Zero c LeZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl

-- | 'substSubstParamsU' on each term of a list.
substSubstParamsUs :: foreach (c :: Nat) (s :: U) (us :: List U) (as :: List U) -> substUs c s (substParamsUs us as) :~: substParamsUs (substUs c s us) as
substSubstParamsUs _ _ _ [] = Refl
substSubstParamsUs c s us (a : as) = case substSubstParamsU c s us a of
    Refl -> case substSubstParamsUs c s us as of
        Refl -> Refl
'''

NAMES = ['U (..)', 'shiftU (..)', 'shiftUs (..)', 'substVarU (..)', 'substU (..)', 'substUs (..)', 'instU (..)',
         'bullet (..)', 'appendU (..)', 'applyU (..)', 'nthU (..)', 'shiftApplyU (..)', 'substApplyU (..)', 'shiftNthU (..)',
         'substNthU (..)', 'shiftAppendU (..)', 'substAppendU (..)', 'applyAppendU (..)',
         'substParamsU (..)', 'substParamsUs (..)', 'shiftParamsU (..)', 'shiftParamsUs (..)',
         'substSubstParamsU (..)', 'substSubstParamsUs (..)']
for fam in ['substShift', 'shiftShift', 'shiftSubst', 'shiftInst', 'substSubst']:
    NAMES += [f"{fam}U (..)", f"{fam}Us (..)"]

HEADER = '''{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The erased terms of the consistency proof of the second kernel (Note
[Erased terms] in "DHCore.Dep.Erase"): one syntax for types and
expressions, without type annotations, casts and coercions. The shift and
substitution functions have the lemmas of "DHCore.Lemmas". See Note
[Variable lemmas by comparison] in "DHCore.Arith".

scripts/gen-dep-untyped.py generates this module from a table of the
constructors.
-}
module DHCore.Dep.Untyped (
''' + "".join(f"    {n},\n" for n in NAMES) + ''') where

import DHCore.Arith
import DHCore.Lemmas (shiftVarShiftVar, thickShiftVar)
import DHCore.Type (shiftVar, thick)
import DHCore.Typing (Lt (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

'''

print(HEADER + defs() + "\n" + OPS + "\n" + families() + "\n" + VARS)
