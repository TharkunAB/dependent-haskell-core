#!/usr/bin/env python3
"""Generate src/DHCore/Dep/Untyped.hs: the erased terms of the consistency
proof of the second kernel, their shift and substitution functions, and the
commutation lemmas of "DHCore.Lemmas" for them.

Each lemma family has one equation for each constructor, and the equation
follows from the fields and from the binders. The constructor table (CTORS)
is the definition of the datatype.

Usage: scripts/gen-dep-untyped.py > src/DHCore/Dep/Untyped.hs
       scripts/gen-dep-untyped.py runtime > src/DHCore/Dep/EraseThm/RuntimeLemmas.hs
       then run fourmolu on the files.
"""
import re
import sys

# Fields: 'N' (a number), 'U' (a term), 'B' (a term under a binder), 'Us' (a list).
CTORS = [
    ('UVisibility', ['Visibility'], 'The nominal class of a function binder.'),
    ('ULit', ['PrimLit'], "An unboxed primitive literal."),
    ('ULam', ['B'], "A lambda: a term, type or coercion lambda. The body binds index 0."),
    ('UPack', ['U', 'U'], "A package witness and payload."),
    ('UOpen', ['U', 'BB'], "A package opening. The payload binds index zero and the witness binds index one."),
    ('UApp', ['U', 'U'], "An application to a term, a type or a coercion."),
    ('UCon', ['N', 'N', 'Us'], "A constructor: the datatype, the constructor and the arguments\n      (existential types, a constant for each equation, and fields)."),
    ('UNode', ['N', 'N', 'Us'], "A former that is not a redex: a tag, a datatype and the arguments.\n      See Note [Erased terms] in \"DHCore.Dep.Erase\"."),
    ('UTyApp', ['U', 'U'], "A curried type application."),
    ('UBind', ['B'], "A binder that is not a lambda (the body of a type former)."),
    ('UNom', ['U'], "A nominal barrier: newtype unfolding and phantom dropping do not cross it."),
    ('UCase', ['U', 'Us'], "An ordinary match."),
    ('UCaseLit', ['U', 'Keys', 'Bs', 'B'], 'A strict literal match. Each branch binds the observed literal.'),
    ('UCaseR', ['U', 'Us'], "A retained match: an alternative also gets a constant."),
    ('UFam', ['N', 'Us'], "A saturated family application with nominal arguments."),
    ('UFix', ['B'], "A fixed point. The body binds index 0."),
]


def pats(fields):
    names = []
    for k, f in enumerate(fields):
        names.append('_' if f in ('N', 'PrimLit', 'Keys', 'Visibility') else f"a{k}")
    return names


def con_pat(c, fields, names=None):
    names = names or pats(fields)
    return f"({c} {' '.join(names)})"


def defs():
    out = []
    out.append("""-- | Nominal classes of value and private dictionary binders.
data VisibilityClass = VisibleClass | InvisibleClass | DictionaryClass
    deriving (Eq, Show)

-- | Erased terms. See Note [Erased terms] in "DHCore.Dep.Erase".
data U
    = -- | A variable.
      UVar Nat""")
    for c, fs, doc in CTORS:
        ty = ' '.join({'N': 'Nat', 'PrimLit': 'PrimLit', 'Visibility': 'VisibilityClass', 'Keys': '(List PrimLit)', 'Bs': '(List U)', 'U': 'U', 'B': 'U', 'BB': 'U', 'Us': '(List U)'}[f] for f in fs)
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
            rhs.append({'N': v, 'PrimLit': v, 'Visibility': v, 'Keys': v, 'Bs': f"(shiftUs (Succ c) {v})", 'U': f"(shiftU c {v})", 'B': f"(shiftU (Succ c) {v})", 'BB': f"(shiftU (Succ (Succ c)) {v})", 'Us': f"(shiftUs c {v})"}[f])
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
            rhs.append({'N': v, 'PrimLit': v, 'Visibility': v, 'Keys': v, 'Bs': f"(substUs (Succ c) (shiftU Zero s) {v})", 'U': f"(substU c s {v})", 'B': f"(substU (Succ c) (shiftU Zero s) {v})", 'BB': f"(substU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) {v})", 'Us': f"(substUs c s {v})"}[f])
        out.append(f"substU c s ({c} {' '.join(lhs)}) = {c} {' '.join(rhs)}")
    out.append("""
-- | 'substU' on each term of a list.
substUs :: Nat -> U -> List U -> List U
substUs _ _ [] = []
substUs c s (t : ts) = substU c s t : substUs c s ts
""")
    return "\n".join(out)


HEAD = {'substShift': 'c s', 'shiftShift': 'le', 'shiftSubst': 'i c le s', 'shiftInst': 'j c le t', 'substSubst': 'j c le s t'}
WILD = {'substShift': '_ _', 'shiftShift': '_', 'shiftSubst': '_ _ _ _', 'shiftInst': '_ _ _ _', 'substSubst': '_ _ _ _ _'}
SIG = {
    'substShift': ("foreach (c :: Nat) (s :: U) (t :: {X}) -> {su} c s ({sh} c t) :~: t"),
    'shiftShift': ("forall (i :: Nat) (c :: Nat).\n    LE i c ->\n    foreach (t :: {X}) ->\n    {sh} (Succ c) ({sh} i t) :~: {sh} i ({sh} c t)"),
    'shiftSubst': ("foreach (i :: Nat) (c :: Nat) ->\n    LE i c ->\n    foreach (s :: U) (t :: {X}) ->\n    {su} (Succ c) (shiftU i s) ({sh} i t) :~: {sh} i ({su} c s t)"),
    'shiftInst': ("foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (t :: U) (b :: {X}) ->\n    {sh} c ({su} j t b) :~: {su} j (shiftU c t) ({sh} (Succ c) b)"),
    'substSubst': ("foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (s :: U) (t :: U) (b :: {X}) ->\n    {su} c s ({su} j t b) :~: {su} j (substU c s t) ({su} (Succ c) (shiftU j s) b)"),
}
PREFIX = {
    'substShift': [], 'shiftShift': [],
    'shiftSubst': ["shiftShiftU (LEZero :: LE Zero i) s"],
    'shiftInst': ["shiftShiftU (LEZero :: LE Zero c) t"],
    'substSubst': ["shiftSubstU Zero c LEZero s t", "shiftShiftU (LEZero :: LE Zero j) s"],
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
    'shiftShift': "shiftShiftU le (UVar x) = case shiftVarShiftVarE le x of\n    Refl -> Refl",
    'shiftSubst': "shiftSubstU i c le s (UVar x) = shiftSubstVarU x i c le s (tri x c) (dich i x)",
    'shiftInst': "shiftInstU j c le t (UVar x) = shiftInstVarU x j c le t (tri x j)",
    'substSubst': "substSubstU j c le s t (UVar x) = substSubstVarU x j c le s t (tri x j)",
}


def enter_binder(proof):
    depth = {'i': '(Succ i)', 'c': '(Succ c)', 'j': '(Succ j)', 'le': '(LESucc le)',
             's': '(shiftU Zero s)', 't': '(shiftU Zero t)'}
    return re.sub(r'\b(i|c|j|le|s|t)\b', lambda match: depth[match.group()], proof)


def call(fam, f, v):
    if f == 'BB':
        return enter_binder(call(fam, 'B', v))
    n = fam + ('Us' if f in ('Us', 'Bs') else 'U')
    if f not in ('B', 'Bs'):
        return f"{n} {HEAD[fam]} {v}"
    return {
        'substShift': f"{n} (Succ c) (shiftU Zero s) {v}",
        'shiftShift': f"{n} (LESucc le) {v}",
        'shiftSubst': f"{n} (Succ i) (Succ c) (LESucc le) (shiftU Zero s) {v}",
        'shiftInst': f"{n} (Succ j) (Succ c) (LESucc le) (shiftU Zero t) {v}",
        'substSubst': f"{n} (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) {v}",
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


def families(ctors):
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
                for c, fs, _ in ctors:
                    names = pats(fs)
                    calls = [call(fam, f, f"a{k}") for k, f in enumerate(fs) if f not in ('N', 'PrimLit', 'Keys', 'Visibility')]
                    pre = PREFIX[fam] if any(f in ('B', 'Bs', 'BB') for f in fs) else []
                    if 'BB' in fs:
                        pre = pre + [enter_binder(proof) for proof in PREFIX[fam]]
                    if not calls:
                        out.append(f"{n} {WILD[fam]} {con_pat(c, fs, names)} = Refl")
                    else:
                        out.append(f"{n} {HEAD[fam]} {con_pat(c, fs, names)} = " + chain(pre + calls))
            else:
                out.append(f"{n} {WILD[fam]} [] = Refl")
                out.append(f"{n} {HEAD[fam]} (x : xs) = " + chain([call(fam, 'U', 'x'), call(fam, 'Us', 'xs')]))
            out.append("")
    return "\n".join(out)


VARS = r'''-- | The variable case of 'shiftSubstU'.
shiftSubstVarU ::
    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) ->
    Tri x c ->
    Dich i x ->
    substVarU (shiftU i s) (thick (Succ c) (shiftVar i x)) :~: shiftU i (substVarU s (thick c x))
shiftSubstVarU x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarU x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of
            Refl -> Refl
shiftSubstVarU _ i c le _ (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of
            Refl -> Refl
shiftSubstVarU _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of
                Refl -> Refl

-- | The variable case of 'shiftInstU'.
shiftInstVarU ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) ->
    Tri x j ->
    shiftU c (substVarU t (thick j x)) :~: substVarU (shiftU c t) (thick j (shiftVar (Succ c) x))
shiftInstVarU x j c le _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarU _ j c le _ (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of
        Refl -> Refl
shiftInstVarU _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

-- | The variable case of 'substSubstU'.
substSubstVarU ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) ->
    Tri x j ->
    substU c s (substVarU t (thick j x))
        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) x))
substSubstVarU x j c le _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarU _ j c le _ _ (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of
        Refl -> Refl
substSubstVarU _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAboveU y j c le s t jy (tri y c)

{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarU'. -}
substSubstAboveU ::
    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) ->
    LE j y ->
    Tri y c ->
    substU c s (UVar y)
        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) (Succ y)))
substSubstAboveU y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of
            Refl -> Refl
substSubstAboveU _ j c _ s t _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case substShiftU j (substU c s t) s of
            Refl -> Refl
substSubstAboveU _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of
            Refl -> Refl
'''

COERCION_MARKER = r'''    UNode (Succ (Succ Zero)) Zero
        [ UNom (UCon Zero (Succ Zero) [])
        , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
        , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UVar Zero, UBind (UVar (Succ Zero))])
        ]'''

OPS = r'''-- | Closed dummy erased term (the erasure of 'unitBody', disjoint from @UNode Zero@).
uBullet :: U
uBullet =
@COERCION_MARKER@

-- | An application to many arguments.
applyU :: U -> List U -> U
applyU f [] = f
applyU f (a : as) = applyU (UApp f a) as

-- | Curried type application to a list of argument terms, left to right.
applyTyU :: U -> List U -> U
applyTyU f [] = f
applyTyU f (a : as) = applyTyU (UTyApp f a) as

-- | An erased type constructor applied to a list of argument terms.
uConApp :: Nat -> List U -> U
uConApp d as = applyTyU (UNode Zero d []) as

-- | The result of decomposing an erased curried type-constructor spine.
data UConSpine
    = NoUConSpine
    | IsUConSpine Nat (List U)
    deriving (Eq, Show)

-- | Accumulate arguments of a curried type-constructor spine.
uConSpineAcc :: U -> List U -> UConSpine
uConSpineAcc (UNode Zero d []) acc = IsUConSpine d acc
uConSpineAcc (UTyApp f a) acc = uConSpineAcc f (a : acc)
uConSpineAcc (UNode Zero _ (_ : _)) _ = NoUConSpine
uConSpineAcc (UNode (Succ _) _ _) _ = NoUConSpine
uConSpineAcc (UVisibility _) _ = NoUConSpine
uConSpineAcc (ULit _) _ = NoUConSpine
uConSpineAcc (UVar _) _ = NoUConSpine
uConSpineAcc (ULam _) _ = NoUConSpine
uConSpineAcc (UApp _ _) _ = NoUConSpine
uConSpineAcc (UPack _ _) _ = NoUConSpine
uConSpineAcc (UOpen _ _) _ = NoUConSpine
uConSpineAcc (UCon _ _ _) _ = NoUConSpine
uConSpineAcc (UBind _) _ = NoUConSpine
uConSpineAcc (UNom _) _ = NoUConSpine
uConSpineAcc (UCase _ _) _ = NoUConSpine
uConSpineAcc (UCaseLit _ _ _ _) _ = NoUConSpine
uConSpineAcc (UCaseR _ _) _ = NoUConSpine
uConSpineAcc (UFam _ _) _ = NoUConSpine
uConSpineAcc (UFix _) _ = NoUConSpine

-- | Decompose an erased type-constructor spine @uConApp d as@.
uConSpine :: U -> UConSpine
uConSpine u = uConSpineAcc u []

-- | The term at a position of a list, or 'uBullet' when the list is too short.
nthU :: List U -> Nat -> U
nthU [] _ =
@COERCION_MARKER@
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

-- | A shift moves into a curried type application spine.
shiftApplyTyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyTyU f as) :~: applyTyU (shiftU c f) (shiftUs c as)
shiftApplyTyU _ _ [] = Refl
shiftApplyTyU c f (a : as) = case shiftApplyTyU c (UTyApp f a) as of
    Refl -> Refl

-- | A substitution moves into a curried type application spine.
substApplyTyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyTyU f as) :~: applyTyU (substU c s f) (substUs c s as)
substApplyTyU _ _ _ [] = Refl
substApplyTyU c s f (a : as) = case substApplyTyU c s (UTyApp f a) as of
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

-- | Instantiate a package body first at its witness, then at its payload.
openU :: U -> U -> U -> U
openU w x b = substU Zero x (substU (Succ Zero) (shiftU Zero w) b)

-- | Opening commutes with weakening.
shiftOpenU :: foreach (c :: Nat) (w :: U) (x :: U) (b :: U) -> shiftU c (openU w x b) :~: openU (shiftU c w) (shiftU c x) (shiftU (Succ (Succ c)) b)
shiftOpenU c w x b = case shiftInstU Zero c LEZero x (substU (Succ Zero) (shiftU Zero w) b) of
    Refl -> case shiftInstU (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero w) b of
        Refl -> case shiftShiftU (LEZero :: LE Zero c) w of Refl -> Refl

-- | Opening commutes with substitution.
substOpenU :: foreach (c :: Nat) (s :: U) (w :: U) (x :: U) (b :: U) -> substU c s (openU w x b) :~: openU (substU c s w) (substU c s x) (substU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) b)
substOpenU c s w x b = case substSubstU Zero c LEZero s x (substU (Succ Zero) (shiftU Zero w) b) of
    Refl -> case substSubstU (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero s) (shiftU Zero w) b of
        Refl -> case shiftSubstU Zero c LEZero s w of
            Refl -> case shiftShiftU (LEZero :: LE Zero Zero) s of Refl -> Refl

-- | Simultaneous parameter substitution on erased terms, for newtype unfolding.
substParamsU :: List U -> U -> U
substParamsU _ (UVisibility l) = UVisibility l
substParamsU _ (ULit l) = ULit l
substParamsU us (UVar x) = nthU us x
substParamsU us (ULam b) = ULam (substParamsU (UVar Zero : shiftUs Zero us) b)
substParamsU us (UPack w x) = UPack (substParamsU us w) (substParamsU us x)
substParamsU us (UOpen p b) = UOpen (substParamsU us p) (substParamsU (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b)
substParamsU us (UApp f a) = UApp (substParamsU us f) (substParamsU us a)
substParamsU us (UCon d i as) = UCon d i (substParamsUs us as)
substParamsU us (UNode t d as) = UNode t d (substParamsUs us as)
substParamsU us (UTyApp f a) = UTyApp (substParamsU us f) (substParamsU us a)
substParamsU us (UBind b) = UBind (substParamsU (UVar Zero : shiftUs Zero us) b)
substParamsU us (UNom a) = UNom (substParamsU us a)
substParamsU us (UCase s alts) = UCase (substParamsU us s) (substParamsUs us alts)
substParamsU us (UCaseLit s keys alts def) = UCaseLit (substParamsU us s) keys (substParamsUs (UVar Zero : shiftUs Zero us) alts) (substParamsU (UVar Zero : shiftUs Zero us) def)
substParamsU us (UCaseR s alts) = UCaseR (substParamsU us s) (substParamsUs us alts)
substParamsU us (UFam f args) = UFam f (substParamsUs us args)
substParamsU us (UFix b) = UFix (substParamsU (UVar Zero : shiftUs Zero us) b)

-- | 'substParamsU' on each term of a list.
substParamsUs :: List U -> List U -> List U
substParamsUs _ [] = []
substParamsUs us (a : as) = substParamsU us a : substParamsUs us as

-- | Parameter substitution moves into a curried type application spine.
substParamsApplyTyU :: foreach (us :: List U) (f :: U) (as :: List U) -> substParamsU us (applyTyU f as) :~: applyTyU (substParamsU us f) (substParamsUs us as)
substParamsApplyTyU _ _ [] = Refl
substParamsApplyTyU us f (a : as) = substParamsApplyTyU us (UTyApp f a) as

-- | A shift moves into parameter substitution on erased terms.
shiftParamsU :: foreach (c :: Nat) (us :: List U) (u :: U) -> shiftU c (substParamsU us u) :~: substParamsU (shiftUs c us) u
shiftParamsU _ _ (UVisibility _) = Refl
shiftParamsU _ _ (ULit _) = Refl
shiftParamsU c us (UVar x) = shiftNthU c us x
shiftParamsU c us (ULam b) = case shiftShiftUs (LEZero :: LE Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
shiftParamsU c us (UPack w x) = case shiftParamsU c us w of
    Refl -> case shiftParamsU c us x of Refl -> Refl
shiftParamsU c us (UOpen p b) = case shiftParamsU c us p of
    Refl -> case shiftShiftUs (LEZero :: LE Zero c) us of
        Refl -> case shiftShiftUs (LEZero :: LE Zero (Succ c)) (UVar Zero : shiftUs Zero us) of
            Refl -> case shiftParamsU (Succ (Succ c)) (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b of Refl -> Refl
shiftParamsU c us (UApp f a) = case shiftParamsU c us f of
    Refl -> case shiftParamsU c us a of
        Refl -> Refl
shiftParamsU c us (UCon _ _ as) = case shiftParamsUs c us as of
    Refl -> Refl
shiftParamsU c us (UNode _ _ as) = case shiftParamsUs c us as of
    Refl -> Refl
shiftParamsU c us (UTyApp f a) = case shiftParamsU c us f of
    Refl -> case shiftParamsU c us a of
        Refl -> Refl
shiftParamsU c us (UBind b) = case shiftShiftUs (LEZero :: LE Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
shiftParamsU c us (UNom a) = case shiftParamsU c us a of
    Refl -> Refl
shiftParamsU c us (UCase s alts) = case shiftParamsU c us s of
    Refl -> case shiftParamsUs c us alts of
        Refl -> Refl
shiftParamsU c us (UCaseLit s _ alts def) = case shiftParamsU c us s of
    Refl -> case shiftShiftUs (LEZero :: LE Zero c) us of
        Refl -> case shiftParamsUs (Succ c) (UVar Zero : shiftUs Zero us) alts of
            Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) def of
                Refl -> Refl
shiftParamsU c us (UCaseR s alts) = case shiftParamsU c us s of
    Refl -> case shiftParamsUs c us alts of
        Refl -> Refl
shiftParamsU c us (UFam _ args) = case shiftParamsUs c us args of Refl -> Refl
shiftParamsU c us (UFix b) = case shiftShiftUs (LEZero :: LE Zero c) us of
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
substSubstParamsU _ _ _ (UVisibility _) = Refl
substSubstParamsU _ _ _ (ULit _) = Refl
substSubstParamsU c s us (UVar x) = substNthU c s us x
substSubstParamsU c s us (ULam b) = case shiftSubstUs Zero c LEZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
substSubstParamsU c s us (UPack w x) = case substSubstParamsU c s us w of
    Refl -> case substSubstParamsU c s us x of Refl -> Refl
substSubstParamsU c s us (UOpen p b) = case substSubstParamsU c s us p of
    Refl -> case shiftSubstUs Zero c LEZero s us of
        Refl -> case shiftSubstUs Zero (Succ c) LEZero (shiftU Zero s) (UVar Zero : shiftUs Zero us) of
            Refl -> case substSubstParamsU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b of Refl -> Refl
substSubstParamsU c s us (UApp f a) = case substSubstParamsU c s us f of
    Refl -> case substSubstParamsU c s us a of
        Refl -> Refl
substSubstParamsU c s us (UCon _ _ as) = case substSubstParamsUs c s us as of
    Refl -> Refl
substSubstParamsU c s us (UNode _ _ as) = case substSubstParamsUs c s us as of
    Refl -> Refl
substSubstParamsU c s us (UTyApp f a) = case substSubstParamsU c s us f of
    Refl -> case substSubstParamsU c s us a of
        Refl -> Refl
substSubstParamsU c s us (UBind b) = case shiftSubstUs Zero c LEZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
substSubstParamsU c s us (UNom a) = case substSubstParamsU c s us a of
    Refl -> Refl
substSubstParamsU c s us (UCase s0 alts) = case substSubstParamsU c s us s0 of
    Refl -> case substSubstParamsUs c s us alts of
        Refl -> Refl
substSubstParamsU c s us (UCaseLit s0 _ alts def) = case substSubstParamsU c s us s0 of
    Refl -> case shiftSubstUs Zero c LEZero s us of
        Refl -> case substSubstParamsUs (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) alts of
            Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) def of
                Refl -> Refl
substSubstParamsU c s us (UCaseR s0 alts) = case substSubstParamsU c s us s0 of
    Refl -> case substSubstParamsUs c s us alts of
        Refl -> Refl
substSubstParamsU c s us (UFam _ args) = case substSubstParamsUs c s us args of Refl -> Refl
substSubstParamsU c s us (UFix b) = case shiftSubstUs Zero c LEZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl

-- | 'substSubstParamsU' on each term of a list.
substSubstParamsUs :: foreach (c :: Nat) (s :: U) (us :: List U) (as :: List U) -> substUs c s (substParamsUs us as) :~: substParamsUs (substUs c s us) as
substSubstParamsUs _ _ _ [] = Refl
substSubstParamsUs c s us (a : as) = case substSubstParamsU c s us a of
    Refl -> case substSubstParamsUs c s us as of
        Refl -> Refl
'''.replace('@COERCION_MARKER@', COERCION_MARKER)

NAMES = ['VisibilityClass (..)', 'U (..)', 'uBullet (..)', 'shiftU (..)', 'shiftUs (..)', 'substVarU (..)', 'substU (..)', 'substUs (..)',
         'applyU (..)', 'applyTyU (..)', 'uConApp (..)', 'UConSpine (..)', 'uConSpineAcc (..)', 'uConSpine (..)',
         'nthU (..)', 'shiftApplyU (..)', 'substApplyU (..)', 'shiftApplyTyU (..)', 'substApplyTyU (..)',
         'shiftNthU (..)', 'substNthU (..)',
         'openU (..)', 'shiftOpenU (..)', 'substOpenU (..)', 'substParamsU (..)', 'substParamsUs (..)', 'substParamsApplyTyU (..)',
         'shiftParamsU (..)', 'shiftParamsUs (..)',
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
import DHCore.Dep.Prim (PrimLit)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

'''

# Runtime terms use the same de Bruijn operations. The binder and list fields
# below must follow DHCore.Dep.EraseThm.Runtime. N denotes any unchanged field.
RUNTIME_CTORS = [
    ('RLam', ['B']), ('RApp', ['U', 'U']),
    ('RBox', ['B']), ('RUnbox', ['U']), ('RCoLam', ['B']), ('RCoApp', ['U']),
    ('RCon', ['N', 'N', 'N', 'Us']), ('RCase', ['U', 'Us']), ('RCaseR', ['U', 'Us']),
    ('RCaseLit', ['U', 'Keys', 'Bs', 'B']),
    ('RLit', ['PrimLit']),
    ('RLet', ['U', 'B']), ('RFix', ['B']), ('RAbsurd', []),
]

def runtime_lemmas():
    names = {'U': 'RTerm', 'UVar': 'RVar', 'substVarU': 'substRVar'}
    for stem in ('shift', 'subst', 'shiftShift', 'substShift', 'shiftSubst',
                 'shiftInst', 'substSubst', 'shiftInstVar', 'shiftSubstVar',
                 'substSubstVar', 'substSubstAbove'):
        names[stem + 'U'] = stem + 'RTerm'
        names[stem + 'Us'] = stem + 'RTerms'
    proofs = families([(ctor, fields, '') for ctor, fields in RUNTIME_CTORS]) + "\n" + VARS
    proofs = re.sub(r'\b[A-Za-z][A-Za-z0-9]*\b', lambda word: names.get(word[0], word[0]), proofs)
    return """{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Runtime shift and substitution laws. Generated by scripts/gen-dep-untyped.py runtime.
module DHCore.Dep.EraseThm.RuntimeLemmas (
    shiftShiftRTerm (..),
    substShiftRTerms (..),
    shiftInstRTerm (..),
    shiftInstRTerms (..),
    substSubstRTerm (..),
    substSubstRTerms (..),
) where

import DHCore.Arith
import DHCore.Dep.EraseThm.Runtime
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

""" + proofs

if sys.argv[1:] == ['runtime']:
    print(runtime_lemmas())
elif not sys.argv[1:]:
    print(HEADER + defs() + "\n" + OPS + "\n" + families(CTORS) + "\n" + VARS)
else:
    raise SystemExit("usage: gen-dep-untyped.py [runtime]")
