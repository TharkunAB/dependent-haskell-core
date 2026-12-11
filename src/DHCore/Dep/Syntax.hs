{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The syntax of the second kernel: kinds, types, coercions and
expressions of index-disciplined Dependent Core, with one de Bruijn
namespace for all variables.

See Note [One namespace], Note [Substitution with three replacements],
Note [Expressions in types] and Note [Coherent replacements].
-}
module DHCore.Dep.Syntax (
    Kind (..),
    IntWidth (..),
    PrimTy (..),
    UnliftedRep (..),
    PrimLit (..),
    primRep (..),
    litType (..),
    MatchFlag (..),
    matchFlagTag (..),
    matchableTy (..),
    oneMultTy (..),
    manyMultTy (..),
    PackMarker,
    PushedWitness,
    PushedPayload,
    PackKindCo,
    adjustPackWitness (..),
    unmatchableTy (..),
    kArr (..),
    ExistsFlag (..),
    RetVis (..),
    TermMode (..),
    termModeTag (..),
    SizeSort (..),
    sizeSortTag (..),
    sizeSortKind (..),
    SizeOrdRel (..),
    sizeOrdPred (..),
    existsFlagTag (..),
    Ty (..),
    unitBody (..),
    applyTyArgs (..),
    tConApp (..),
    ConSpine (..),
    tConSpineAcc (..),
    tConSpine (..),
    appendTys (..),
    Co (..),
    KCo (..),
    RCo (..),
    SubMultCo (..),
    isAtomSubMult (..),
    SizeOrdEv (..),
    SizeSubEv (..),
    isAtomSizeSub (..),
    RArg (..),
    SlotTag (..),
    tagsTmTys (..),
    Expr (..),
    Repl (..),
    replTy (..),
    replCo (..),
    replRCo (..),
    replSizeOrd (..),
    replSizeSub (..),
    replE (..),
    shiftRepl (..),
    substRepl (..),
    cohRepl (..),
    cohEvidence (..),
    repRepl (..),
    sizeOrdRepl (..),
    sizeSubRepl (..),
    instSizeSubDelay (..),
    shiftEvidenceN (..),
    typeRepl (..),
    termRepl (..),
    openPackBody (..),
    openPackArms (..),
    coerRepl (..),
    shiftKind (..),
    substKind (..),
    shiftTy (..),
    shiftTys (..),
    substVar (..),
    substTy (..),
    substTys (..),
    instTy (..),
    instKind (..),
    instKindCo (..),
    castKindVar (..),
    adjustAllBody (..),
    adjustFunBody (..),
    instTyE (..),
    instTmE (..),
    instCoE (..),
    adjustLamBody (..),
    adjustTLamBody (..),
    adjustCoLamBody (..),
    adjustFixBody (..),
    instTm (..),
    lowerTy (..),
    instCo (..),
    instRCo (..),
    instSubMultCo (..),
    instTmSubMultCo (..),
    allTagTmLen (..),
    reflectConFlag (..),
    reflectCon (..),
    shiftCo (..),
    shiftCos (..),
    substCoVar (..),
    substRCoVar (..),
    substCo (..),
    substCos (..),
    shiftKCo (..),
    substKCo (..),
    shiftRCo (..),
    shiftRArg (..),
    shiftRArgs (..),
    substRCo (..),
    substRArg (..),
    substRArgs (..),
    shiftSubMultCo (..),
    substSubMultCo (..),
    shiftSizeOrd (..),
    substSizeOrdVar (..),
    substSizeOrd (..),
    shiftSizeSub (..),
    substSizeSubVar (..),
    substSizeSub (..),
    shiftE (..),
    shiftEs (..),
    substEVar (..),
    substE (..),
    substEs (..),
    reflect (..),
    reflects (..),
    unreflect (..),
    retainedCaseTerm (..),
    caseTerm (..),
    unreflects (..),
    nthTy (..),
    Arg (..),
    argTy (..),
    argCo (..),
    argAt (..),
    lenArgs (..),
    argRepl (..),
    tyArgs (..),
    shiftArg (..),
    shiftArgs (..),
    substArg (..),
    substArgs (..),
    addNat (..),
    ltNat (..),
    coVarBelowFlag (..),
    rcoVarBelowFlag (..),
    coVarBelow (..),
    rcoVarBelow (..),
    sizeOrdVarBelowFlag (..),
    sizeOrdVarBelow (..),
    sizeSubVarBelowFlag (..),
    sizeSubVarBelow (..),
    shiftReplN (..),
    shiftTyN (..),
    shiftTysN (..),
    shiftEN (..),
    shiftCoN (..),
    shiftKCoN (..),
    idVarsPrefix (..),
    substParamsKindD (..),
    substParamsD (..),
    substParamsListD (..),
    substParamsCoD (..),
    substParamsCosD (..),
    substParamsKCoD (..),
    substParamsRCoD (..),
    substParamsRArgD (..),
    substParamsRArgsD (..),
    substParamsSubMultCoD (..),
    substParamsSizeOrdD (..),
    substParamsSizeSubD (..),
    substParamsArgD (..),
    substParamsArgsD (..),
    substParamsED (..),
    substParamsEsD (..),
    substParamsKind (..),
    substParams (..),
    substParamsList (..),
    iterSubstKind (..),
    iterSubstTy (..),
    iterSubstTys (..),
    iterSubstCo (..),
    iterSubstCos (..),
    iterSubstKCo (..),
    iterSubstRCo (..),
    iterSubstRArg (..),
    iterSubstRArgs (..),
    iterSubstSubMultCo (..),
    iterSubstSizeOrd (..),
    iterSubstSizeSub (..),
    iterSubstE (..),
    iterSubstEs (..),
    revAppendTys (..),
    revTys (..),
    altTy (..),
    applyArgs (..),
) where

import DHCore.Dep.Prim (PrimLit (..), PrimTy (..), UnliftedRep (..), litType (..), primRep (..))
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Type (shiftVar, thick)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [One namespace]
~~~~~~~~~~~~~~~~~~~~~~~
Types mention term variables ('TVar' is also the form of @TermVarTy@), so
type variables, term variables and coercion variables share one de Bruijn
namespace, as in GHC Core and in the DC calculus. A context is a telescope
of entries (see "DHCore.Dep.Typing"). Each binder of each syntax category
binds index 0: 'TAll' and 'TExists' bind a type variable, 'TPi' binds a
retained term variable. 'TCoArr' and 'TCoArrR' bind nominal and
representational coercions. The matching expression binders extend the same
telescope.

Thus one shift function and one substitution function on each syntax
category serve all kinds of variables. The typing rules decide which
variable may occur where.
-}

{- Note [Substitution with three replacements]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A variable can occur in a type position ('TVar'), in a coercion position
('CoVar') and in an expression position ('EVar'). Types contain
expressions ('TTm') and coercions contain types and expressions, so every
substitution function takes one replacement for each position, as a
'Repl'. The callers give the replacements that fit the kind of the
variable:

  * a type variable: the type, and junk for the others ('typeRepl');
  * a term variable: its type form ('reflect') and the expression
    ('termRepl');
  * a coercion variable: the coercion, and junk for the others
    ('coerRepl').

The typing rules ensure that a variable occurs only in the positions of its
kind, so the junk replacements never occur in a well-typed result. The junk
values are closed, so that shift and substitution keep them. With one
substitution function for each sort, one set of commutation lemmas and one
substitution lemma for typing cover all binders.
-}

{- Note [Expressions in types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
As in Pico (Eisenberg's thesis, chapter 5), any expression of an index
datatype can occur in a type. An index term keeps its structural form: a
variable is 'TVar', and a constructor tree is 'TPro' of the forms of its
fields. Every other expression @e@ is 'TTm' @e@. 'reflect' computes this
canonical form.

A field type of a datatype does not contain 'TTm' (field types are first
order, see Note [First-order field types] in "DHCore.Dep.Sig"), so
'substParams' gives junk for it, and also for a parameter out of range
('argAt'). The junk is closed, so the lemmas about 'substParams' hold
without a scoping premise.
-}

{- Note [Coercion arguments in types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'TCApp' @f co@ is a type applied to a nominal coercion argument, @τ γ@ in
Pico (Eisenberg's thesis, section 5.6.2, rule Ty_CApp: @τ γ : κ[γ/c]@ for
@τ : Πc:φ.κ@, represented by 'KCoFun'). Separating 'TCApp' from 'TApp' keeps
kinding syntax-directed and preserves total argument projection on 'TApp'.
Parameter environment entries remain 'Arg' (Note [Parameter environment
entries]).

Erasure removes coercions (thesis, section 5.8.3, and Definition C.47).
Thus 'eraseTy' erases @TCApp f co@ to @UTyApp (eraseTy f) uBullet@.
-}

{- Note [Parameter environment entries]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'substParamsD' substitutes an environment for the parameters and the earlier
slots of a declaration. An entry of the environment is an 'Arg': Pico's
argument @ψ ::= τ | {τ} | γ@ (Eisenberg's thesis, section 5.2). 'ArgTy'
holds a type and 'ArgCo' holds a nominal coercion. Pico's irrelevant
argument @{τ}@ has no constructor of its own, because the slot tag of the
declaration gives the relevance. If a rule needs the relevance on the
entry, a third constructor can be added then.

Each sort of variable reads its own projection of the entry: a type or
expression variable reads 'argTy', and a coercion variable reads 'argCo'.
The wrong projection gives closed junk, the same junk as an entry out of
range ('argAt'). The projections agree with the replacements of
'typeRepl' and 'coerRepl' (Note [Substitution with three replacements]).

Shift and substitution map each entry to an entry of the same constructor.
Thus a substitution never changes which projection a variable reads. An
environment of types with coercion entries encoded as types does not have
this property: a substitution can turn a type variable entry into an
encoded coercion, so the read of a coercion variable changes, and
'substParamsD' no longer commutes with substitution.

Under a local binder the environment gets the entry 'ArgTy' @(TVar Zero)@
for that binder. A coercion variable below the local depth @d@ does not
read its entry. It stays bound ('coVarBelow', 'rcoVarBelow'). Thus the
entry of a local coercion binder can be a type entry. This rule also keeps
the role of a local representational coercion variable: a read through the
entry gives a nominal coercion under 'RCoSub', and not the variable.

The instantiation lemma @substParamsInstD@ in "DHCore.Dep.Params"
substitutes for the local binder at depth @d@. It has the premise that
entry @d@ is a type entry. Before the substitution, a coercion variable at
@d@ is local, and it takes the coercion of the replacement. After the
substitution, it reads the coercion of entry @d@. The two agree only for a
type entry. Each use of the lemma instantiates the entry of a type binder.

The parameters of a datatype are types. Thus 'substParams',
'substParamsKind' and 'substParamsList' take a list of types and apply
'tyArgs'. The functions on a constructor telescope in "DHCore.Dep.Sig"
take a list of entries, because a telescope can bind a coercion.
-}

{- Note [Coherent replacements]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A substitution keeps canonical forms, @substTy c s (reflect e) = reflect
(substE c s e)@, when its replacements are coherent: the type replacement
is the 'reflect' of the expression replacement. 'termRepl' is coherent by
definition. A type variable can occur in the expressions of types (Note
[Type variables in expressions]), so its expression replacement is the
canonical expression of its type ('unreflect'), and its type replacement is
the 'reflect' of that expression ('typeRepl'). A coercion variable has no
expression, so its expression replacement is 'ETy' of its type replacement
('coerRepl'), and @reflect (ETy t) = t@. 'ETy' has no typing rule, so it
does not occur in a well-typed result. Thus every substitution of the
kernel is coherent, and the step relation is stable under substitution.
The step of a type application needs one more fact: the substituted
expression @e0@ is the canonical expression of its type form, @unreflect
(reflect e0) = e0@ ('stepSubst' in "DHCore.Dep.StepLemmas").
-}

{- Note [Type variables in expressions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A call in a type can have an erased variable as an argument: in
@forall n m. Tag (plus n m)@, the type is 'TTm' of a call whose arguments
are 'EVar' of the type variables @n@ and @m@. In Pico (Eisenberg's thesis,
section 5.3), a type and the premises of a coercion are checked in
@Rel(Γ)@, where every variable is relevant. When @f \@t@ instantiates such a
variable, the kernel type of the result must be the translation of the
instantiated GHC type, so the expression replacement of a type variable is
the canonical expression of the type: 'unreflect' gives a variable for a
variable, a constructor for a promoted constructor, and the expression of a
'TTm'. A type that has no expression gives 'ETy'.

For a type in canonical form ('reflect' gives each 'TTm' back),
@reflect (unreflect t) = t@. A kinded type is canonical, because the rule
for 'TTm' needs @reflect e = TTm e@.
-}

{- | Kinds: the kind of types ('KType'), unboxed runtime representations
('KUnboxed'), the kind of terms of any well-kinded type ('KTy'), dependent
kind arrows ('KFun', whose codomain binds index 0), and coercion-abstraction
kinds ('KCoFun', @Πc:t1~t2.κ@, whose codomain binds nominal coercion index 0).
-}
data Kind
    = KType
    | KUnboxed UnliftedRep
    | KTy Ty
    | KFun Ty Kind Kind
    | KCoFun Ty Ty Kind
    deriving (Eq, Show)

-- | Non-dependent kind arrow @k1 -> k2@.
kArr :: Kind -> Kind -> Kind
kArr k1 k2 = KFun (TTm (EMatch Matchable)) k1 (shiftKind Zero k2)

-- | Matchability of the binder consumed by a kind application.
data MatchFlag = Matchable | Unmatchable
    deriving (Eq, Show)

-- | Distinguish the two arrow flags in consistency erasure.
{-# NOINLINE matchFlagTag #-}
matchFlagTag :: MatchFlag -> Nat
matchFlagTag Matchable = Zero
matchFlagTag Unmatchable = Succ Zero

-- | Source visibility of a retained value binder.
data RetVis = Required | Specified | Inferred | Dictionary
    deriving (Eq, Show)

-- | Termination mode of a binder or function arrow ('ModeP' programmatic, 'ModeL' logical).
data TermMode = ModeP | ModeL
    deriving (Eq, Show)

{- | Distinguish the two termination modes in consistency erasure.
Keep this call in optimized Core so GHC can check the equations for 'DHCore.Dep.Erase.eraseTy'.
-}
{-# NOINLINE termModeTag #-}
termModeTag :: TermMode -> Nat
termModeTag ModeP = Zero
termModeTag ModeL = Succ Zero

-- | Whether a size index ranges over bounded 'Size' or extended 'ExtSize'.
data SizeSort = SortSize | SortExtSize
    deriving (Eq, Show)

{- | Distinguish the two size sorts in coercion erasure.
Keep this call in optimized Core so GHC can check the equations for 'DHCore.Dep.Erase.eraseTy'.
-}
{-# NOINLINE sizeSortTag #-}
sizeSortTag :: SizeSort -> Nat
sizeSortTag SortSize = Zero
sizeSortTag SortExtSize = Succ Zero

-- | The kind corresponding to a 'SizeSort'.
sizeSortKind :: SizeSort -> Kind
sizeSortKind SortSize = KTy TSize
sizeSortKind SortExtSize = KTy TExtSize

-- | Strict (@<#@) or non-strict (@<=#@) size ordering relation.
data SizeOrdRel = SizeLt | SizeLe
    deriving (Eq, Show)

-- | Build the size ordering predicate type for a relation and sort.
sizeOrdPred :: SizeOrdRel -> SizeSort -> Ty -> Ty -> Ty
sizeOrdPred SizeLt s l r = TSizeLt s l r
sizeOrdPred SizeLe s l r = TSizeLe s l r

-- | The source mode of an erased existential. GHC compares it in type equality.
data ExistsFlag = ExplicitExists | ImplicitExists
    deriving (Eq, Show)

{- | Distinguish the two existential forms in coercion erasure.
Keep this call in optimized Core so GHC can check the equations for 'DHCore.Dep.Erase.eraseTy'.
-}
{-# NOINLINE existsFlagTag #-}
existsFlagTag :: ExistsFlag -> Nat
existsFlagTag ExplicitExists = Zero
existsFlagTag ImplicitExists = Succ Zero

-- | Matchability metadata for an injective type function.
matchableTy :: Ty
matchableTy = TTm (EMatch Matchable)

-- | Matchability metadata for an ordinary function.
unmatchableTy :: Ty
unmatchableTy = TTm (EMatch Unmatchable)

-- | Linear multiplicity @One :: Multiplicity@.
oneMultTy :: Ty
oneMultTy = TMultOne

-- | Unrestricted multiplicity @Many :: Multiplicity@.
manyMultTy :: Ty
manyMultTy = TMultMany

{- Note [Graded multiplicities in Ty and SubMultCo]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Multiplicities live in 'Ty' at kind @KTy TMultiplicity@, mirroring
'TMatchability': 'TMultiplicity' has kind 'KType', 'TMultOne' and 'TMultMany'
are the concrete multiplicities, 'TMultMul' is the product operator, and
multiplicity variables are ordinary 'TVar's bound by 'TAll'. This design keeps
the four-sort 'Tm4' description unchanged and gives shifting, substitution,
scoping, and nominal multiplicity coercions without a fifth variable sort.

Nominal ('Co') and representational ('RCo') coercions remain strictly
equational and symmetric: 'CoArr' and 'RCoArr' relate multiplicities by a
nominal coercion, and 'CoSelMult'/'CoSelMultR' extract a nominal multiplicity
coercion from a function coercion. GHC's one-way multiplicity weakening
(@UnivCo SubMultProv@, @a %1 -> b <: a %w -> b@) is represented separately by
'SubMultCo' and 'ESubMult', which has no symmetry constructor so that
@TMultOne@ and @TMultMany@ stay disjoint in 'Co' and 'RCo'.
-}

-- | Types and index terms.
data Ty
    = {- | A variable: a type variable, or a retained term variable
      (@TermVarTy@).
      -}
      TVar Nat
    | TMatchability
    | -- | The kind-level multiplicity sort @Multiplicity@.
      TMultiplicity
    | -- | Linear multiplicity @One :: Multiplicity@.
      TMultOne
    | -- | Unrestricted multiplicity @Many :: Multiplicity@.
      TMultMany
    | -- | Multiplicity product @MultMul p q :: Multiplicity@.
      TMultMul Ty Ty
    | -- | Abstract bounded size sort @Size :: Type@.
      TSize
    | -- | Abstract extended size sort @ExtSize :: Type@.
      TExtSize
    | -- | Zero size @Size0 :: Size@.
      TSize0
    | -- | Strict successor size @SizeUp i :: Size@ (injective).
      TSizeUp Ty
    | -- | Non-injective size maximum @SizeMax i j :: Size@.
      TSizeMax Ty Ty
    | -- | Finite embedding @Fin i :: ExtSize@ (injective).
      TSizeFin Ty
    | -- | Limit ordinal @Infty :: ExtSize@.
      TSizeInfty
    | -- | Strict size ordering constraint @(i <# j) :: CONSTRAINT ZeroBitRep@ with bounded @Size@ LHS.
      TSizeLt SizeSort Ty Ty
    | -- | Non-strict size ordering constraint @(i <=# j) :: CONSTRAINT ZeroBitRep@.
      TSizeLe SizeSort Ty Ty
    | -- | Directed size subtyping constraint @SizeSub# a b :: CONSTRAINT ZeroBitRep@.
      TSizeSub Ty Ty
    | -- | Coinductive delayed computation @Delayed i f :: Type@.
      TDelayed SizeSort Ty Ty
    | -- | Zero-bit size constraint arrow @p => b@ (non-dependent).
      TSizeArr Ty Ty
    | -- | An ordinary function type: termination mode, matchability, multiplicity, domain, codomain.
      TArr TermMode Ty Ty Ty Ty
    | -- | An erased universal type (@forall@): termination mode, matchability, kind, body. The body binds index 0.
      TAll TermMode Ty Kind Ty
    | -- | An erased existential. The witness binds index 0 in the payload type.
      TExists ExistsFlag Kind Ty
    | {- | A dependent function type (@foreach@): termination mode, visibility,
      multiplicity, domain, codomain. The body binds index 0, a retained term variable.
      -}
      TPi TermMode RetVis Ty Ty Ty
    | -- | A function of a coercion for @t1 ~ t2@. The body binds index 0.
      TCoArr Ty Ty Ty
    | TCoArrR Ty Ty Ty
    | -- | A 0-ary type constructor (applied to arguments via 'TApp').
      TCon Nat
    | -- | A saturated type or constraint family application.
      TFam Nat (List Ty)
    | THidden Expr
    | TPrim PrimTy
    | TSolo Ty
    | -- | Curried type application.
      TApp Ty Ty
    | {- | Kind cast of a higher-kinded type ('KFun' or 'KCoFun'), driven by a
      first-order kind coercion ('KCo') from the source kind to the target kind.
      -}
      TCast Ty KCo
    | {- | Application of a type of kind 'KCoFun' to a nominal coercion
      argument, @τ γ@ in Pico. See Note [Coercion arguments in types].
      -}
      TCApp Ty Co
    | {- | A promoted vanilla constructor: the datatype, the constructor,
      the datatype parameter types, and the index terms of the fields.
      -}
      TPro Nat Nat (List Ty) (List Ty)
    | {- | An expression in a type that is not a variable or promoted
      constructor. See Note [Expressions in types].
      -}
      TTm Expr
    deriving (Eq, Show)

{- | Closed canonical dummy type @forall (a :: Type). a -> a@, invariant under
shifting, substitution, and parameter instantiation, and disjoint from 'TCon'.
Used both as the dummy body of 'SEx' ('KAll') slot types and as the closed junk
type for coercion/lower replacements and out-of-range 'argAt'.
-}
unitBody :: Ty
unitBody = TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))

-- | Apply a type to a list of argument types, from left to right.
applyTyArgs :: Ty -> List Ty -> Ty
applyTyArgs f [] = f
applyTyArgs f (t : ts) = applyTyArgs (TApp f t) ts

-- | A type constructor applied to a list of argument types.
tConApp :: Nat -> List Ty -> Ty
tConApp d ts = applyTyArgs (TCon d) ts

-- | Result of decomposing a curried type-constructor spine.
data ConSpine
    = NoConSpine
    | IsConSpine Nat (List Ty)
    | -- | An opaque endpoint headed by a kind cast or a saturated family.
      IsCastSpine
    deriving (Eq, Show)

-- | Accumulate arguments of a curried type-constructor spine.
tConSpineAcc :: Ty -> List Ty -> ConSpine
tConSpineAcc (THidden _) _ = IsCastSpine
tConSpineAcc (TFam _ _) _ = IsCastSpine
tConSpineAcc (TCon d) acc = IsConSpine d acc
tConSpineAcc (TPrim _) _ = NoConSpine
tConSpineAcc (TSolo _) _ = NoConSpine
tConSpineAcc (TApp f a) acc = tConSpineAcc f (a : acc)
tConSpineAcc TMatchability _ = NoConSpine
tConSpineAcc TMultiplicity _ = NoConSpine
tConSpineAcc TMultOne _ = NoConSpine
tConSpineAcc TMultMany _ = NoConSpine
tConSpineAcc (TMultMul _ _) _ = NoConSpine
tConSpineAcc TSize _ = NoConSpine
tConSpineAcc TExtSize _ = NoConSpine
tConSpineAcc TSize0 _ = NoConSpine
tConSpineAcc (TSizeUp _) _ = NoConSpine
tConSpineAcc (TSizeMax _ _) _ = NoConSpine
tConSpineAcc (TSizeFin _) _ = NoConSpine
tConSpineAcc TSizeInfty _ = NoConSpine
tConSpineAcc (TSizeLt _ _ _) _ = NoConSpine
tConSpineAcc (TSizeLe _ _ _) _ = NoConSpine
tConSpineAcc (TSizeSub _ _) _ = NoConSpine
tConSpineAcc (TDelayed _ _ _) _ = NoConSpine
tConSpineAcc (TSizeArr _ _) _ = NoConSpine
tConSpineAcc (TVar _) _ = NoConSpine
tConSpineAcc (TArr _ _ _ _ _) _ = NoConSpine
tConSpineAcc (TAll _ _ _ _) _ = NoConSpine
tConSpineAcc (TExists _ _ _) _ = NoConSpine
tConSpineAcc (TPi _ _ _ _ _) _ = NoConSpine
tConSpineAcc (TCoArr _ _ _) _ = NoConSpine
tConSpineAcc (TCoArrR _ _ _) _ = NoConSpine
tConSpineAcc (TCast _ _) _ = IsCastSpine
tConSpineAcc (TCApp _ _) _ = IsCastSpine
tConSpineAcc (TPro _ _ _ _) _ = NoConSpine
tConSpineAcc (TTm _) _ = NoConSpine

-- | Decompose @tConApp d ts@ into its type constructor and argument list.
tConSpine :: Ty -> ConSpine
tConSpine t = tConSpineAcc t []

-- | Append two type lists.
appendTys :: List Ty -> List Ty -> List Ty
appendTys [] ys = ys
appendTys (x : xs) ys = x : appendTys xs ys

-- | Nominal coercions.
data Co
    = CoVar Nat
    | CoRefl Ty
    | CoSym Co
    | CoTrans Co Co
    | -- | Congruence through a datatype.
      CoCon Nat (List Co)
    | -- | The branch index, its substitution and its checked left-hand argument vector.
      CoFamily Nat Nat (List Ty) (List Ty)
    | -- | Nominal congruence in every argument of a saturated family.
      CoFamilyCong Nat (List Co)
    | -- | Curried type-application congruence.
      CoApp Co Co
    | -- | Coercion-application congruence (Pico @Co_CApp@).
      CoCApp Co Co Co
    | -- | Left decomposition of a type-application coercion.
      CoAppL Co
    | -- | Right decomposition of a type-application coercion.
      CoAppR Co
    | -- | Congruence through a promoted constructor (fixed parameter types).
      CoPro Nat Nat (List Ty) (List Co)
    | {- | A reduction step of an expression in a type: @TTm e ~ reflect e'@
      when @e@ steps to @e'@.
      -}
      CoStep Expr Expr
    | {- | Argument @k@ of a coercion between two applications of a datatype
      or of a promoted constructor.
      -}
      CoNth Nat Co
    | {- | Congruence into a call: a coercion for each argument of the
      function @f@. It relates @f@ applied to the canonical expressions of
      the left types and of the right types of the coercions (Pico's
      @Co_AppRel@ and @Co_AppIrrel@, with a reflexive function). See Note
      [Congruence into calls] in "DHCore.Dep.Typing".
      -}
      CoCall Expr (List Co)
    | -- Opaque function equality with the equality declaration, endpoints, and proof.
      -- The proof is in the surrounding scope.
      CoFunExt Nat Ty Ty Expr
    | CoCase Ty Co Co (List Co)
    | CoCaseR Ty Co Co Co Co Co (List Co)
    | -- | Nominal equation-slot coercion extracted from pushing a representational coercion into a constructor.
      CoFieldR Nat Nat (List Ty) (List RArg) (List Expr) RCo
    | -- | Nominal left-endpoint projection of a representational coercion on 'TCoArr'.
      CoCoArrL RCo
    | -- | Nominal right-endpoint projection of a representational coercion on 'TCoArr'.
      CoCoArrR RCo
    | -- | Nominal type-endpoint projection of a 'KTy' kind coercion.
      CoKindDom KCo
    | -- | Nominal congruence of a multiplicity product.
      CoMultMul Co Co
    | -- | Nominal multiplicity projection of a nominal function coercion (GHC @SelCo (SelFun SelMult)@).
      CoSelMult Co
    | -- | Nominal multiplicity projection of a representational function coercion (GHC @SelCo (SelFun SelMult)@).
      CoSelMultR RCo
    | -- | Nominal congruence of 'TSizeUp'.
      CoSizeUp Co
    | -- | Injective decomposition of 'TSizeUp'.
      CoSizeUpDom Co
    | -- | Nominal congruence of non-injective 'TSizeMax' (no decomposition).
      CoSizeMax Co Co
    | -- | Nominal congruence of 'TSizeFin'.
      CoSizeFin Co
    | -- | Injective decomposition of 'TSizeFin'.
      CoSizeFinDom Co
    | -- | Nominal congruence of 'TSizeLt'.
      CoSizeLt SizeSort Co Co
    | -- | Nominal congruence of 'TSizeLe'.
      CoSizeLe SizeSort Co Co
    | -- | Nominal left decomposition of 'TSizeLt' or 'TSizeLe'.
      CoSizeOrdL Co
    | -- | Nominal right decomposition of 'TSizeLt' or 'TSizeLe'.
      CoSizeOrdR Co
    | -- | Nominal congruence of 'TSizeSub'.
      CoSizeSub Co Co
    | -- | Nominal left decomposition of 'TSizeSub'.
      CoSizeSubL Co
    | -- | Nominal right decomposition of 'TSizeSub'.
      CoSizeSubR Co
    | -- | Nominal congruence of 'TDelayed'.
      CoDelayed SizeSort Co Co
    | -- | Nominal size-index decomposition of a representational 'TDelayed' coercion.
      CoDelayedSize RCo
    | -- | Nominal body-function decomposition of a representational 'TDelayed' coercion.
      CoDelayedFn RCo
    | -- | Nominal congruence of 'TSizeArr'.
      CoSizeArr Co Co
    | -- | Nominal predicate-domain decomposition of a representational 'TSizeArr' coercion.
      CoSizeArrDom RCo
    | -- | Nominal codomain decomposition of 'TSizeArr'.
      CoSizeArrCod Co
    | -- | Nominal congruence of an ordinary arrow: termination mode, matchability, multiplicity, domain, codomain.
      CoArr TermMode Ty Co Co Co
    | -- | Nominal congruence under a universal quantifier (fixed mode, kind and flag).
      CoAll TermMode Ty Kind Co
    | {- | Nominal congruence under a universal quantifier with varying matchability
      flag and kind coercion (Pico @Co_PiTy@ / GHC non-reflexive @ForAllCo@).
      -}
      CoAllD TermMode Co KCo Co
    | -- | Convert the endpoints of a nominal universal coercion to existential types.
      CoExists ExistsFlag Co
    | -- | Nominal congruence under a dependent function binder (fixed mode, multiplicity and domain).
      CoPi TermMode RetVis RetVis Ty Ty Co
    | -- | Nominal congruence under a dependent function binder (varying multiplicity and domain).
      CoPiD TermMode RetVis RetVis Co Co Co
    | {- | Nominal congruence under a nominal coercion binder (Pico @Co_PiCo@).
      The third argument binds index 0 and must be almost devoid of index 0.
      -}
      CoCoArr Co Co Co
    | -- | Nominal domain decomposition of a dependent function coercion.
      CoPiDom Co
    | -- | Nominal domain decomposition of an arrow coercion.
      CoDom Co
    | -- | Nominal codomain decomposition of an arrow coercion.
      CoCod Co
    | -- | Nominal instantiation of a universal coercion at a nominal argument coercion (Pico @Co_InstIrrel@).
      CoInst Co Co
    | -- | Nominal instantiation of a retained function coercion at a nominal argument coercion (Pico @Co_InstRel@).
      CoInstR Co Co
    | -- | Nominal instantiation of a coercion-arrow coercion at two evidence coercions (Pico @Co_CInst@).
      CoCoInst Co Co Co
    | {- | Heterogeneous nominal coherence coercion (GHC @GRefl Nominal t (MCo co)@,
      Pico @Co_Coherence@): relates a value-kinded type @t@ to its cast
      @TTm (ECast (unreflect t) co)@.
      -}
      CoGRefl Ty Co
    | -- | Nominal coherence of a witness at a converted higher kind.
      CoGReflFun Ty KCo
    | -- | Nominal congruence under an ordinary lambda (Pico @Co_Lam@ for 'ELam').
      CoLam TermMode Ty Co Co
    | -- | Nominal congruence under a retained lambda (Pico @Co_Lam@ at @ρ = Rel@ for 'ELamR').
      CoLamR TermMode RetVis RetVis Ty Co Co
    | -- | Nominal congruence under a type lambda (Pico @Co_Lam@ at @ρ = Irrel@ for 'ETLam').
      CoTLam TermMode KCo Co
    | {- | Nominal congruence under a nominal coercion lambda (Pico @Co_CLam@ for 'ECoLam').
      The third argument binds index 0 and must be almost devoid of index 0.
      -}
      CoCoLam Co Co Co
    | -- | Nominal congruence under a recursive fixpoint (Pico @Co_Fix@ for 'EFix').
      CoFix Co Co
    | -- | Nominal congruence of a local let-binding (Pico @Co_Let@ for 'ELet').
      CoLet Ty Co Co Co
    | -- | Nominal congruence of an absurd term (Pico @Co_Absurd@ for 'EAbsurd').
      CoAbsurd Co Co Co
    deriving (Eq, Show)

{- | First-order kind coercions relating two kinds with the same outer
constructor (Slice 9b item 3). Irreducible @Co_Kind@ ('KCoKind') is deferred
to Slice 11c, and kind-level coercion binders to Slices 9d/11e.
-}
data KCo
    = -- | Reflexive kind coercion.
      KCoRefl Kind
    | -- | Symmetry of a kind coercion.
      KCoSym KCo
    | -- | Transitivity of two kind coercions.
      KCoTrans KCo KCo
    | -- | Lift a nominal type coercion into 'KTy'.
      KCoTy Co
    | -- | Congruence of a dependent function kind (Pico @Co_PiTy@ on 'KFun').
      KCoFunK Co KCo KCo
    | {- | Congruence of a coercion-abstraction kind (Pico @Co_PiCo@ on 'KCoFun').
      The third argument binds index 0 and must be almost devoid of index 0.
      -}
      KCoCoFun Co Co KCo
    | -- | Project the binder-kind coercion from a representational universal coercion.
      KCoAllDom RCo
    deriving (Eq, Show)

{- | Representational coercions: relate types with the same runtime
representation. Separate from nominal 'Co' so that no nominal consumer
accepts a representational coercion.
-}
data RCo
    = RCoVar Nat
    | RCoRefl Ty
    | RCoPackPush Ty Ty Expr RCo
    | RCoReplay Ty Ty Expr Expr
    | RCoSym RCo
    | RCoTrans RCo RCo
    | -- | Lift a nominal coercion to a representational coercion.
      RCoSub Co
    | -- | Newtype axiom: @TCon d ts ~R substParams ts rep@.
      RCoNew Nat (List Ty)
    | -- | Congruence of an ordinary arrow: termination mode, matchability, nominal multiplicity coercion, domain, codomain.
      RCoArr TermMode Ty Co RCo RCo
    | -- | Congruence under a universal quantifier (fixed mode, kind and flag).
      RCoAll TermMode Ty Kind RCo
    | {- | Representational congruence under a universal quantifier with varying
      matchability flag and kind coercion.
      -}
      RCoAllD TermMode Co KCo RCo
    | -- | Convert the endpoints of a representational universal coercion to existential types.
      RCoExists ExistsFlag RCo
    | -- | Congruence under a dependent function binder (fixed mode, multiplicity and domain).
      RCoPi TermMode RetVis RetVis Ty Ty RCo
    | -- | Congruence under a dependent function binder (varying nominal multiplicity and domain).
      RCoPiD TermMode RetVis RetVis Co Co RCo
    | -- | Congruence of a type constructor at its parameter roles (full or partial prefix).
      RCoCon Nat (List RArg)
    | -- | Homogeneous curried representational type-application congruence (nominal argument).
      RCoApp RCo Co
    | -- | Domain decomposition of an arrow coercion.
      RCoDom RCo
    | -- | Project the representational coercion of the lifted singleton field.
      RCoSoloField RCo
    | -- | Codomain decomposition of an arrow coercion.
      RCoCod RCo
    | -- | Instantiation of a universal coercion at a type (equal kinds).
      RCoInst RCo Ty
    | -- | Instantiation of a universal coercion at a 'KTy' term (casts the left argument via 'CoKindDom' and 'KCoAllDom').
      RCoInstK RCo Ty
    | -- | Instantiation of a universal coercion at a higher-kinded type (casts the left argument via 'TCast' and 'KCoAllDom').
      RCoInstArr RCo Ty
    | -- | Domain decomposition of a dependent function coercion.
      RCoPiDom RCo
    | RCoFunDom RCo
    | RCoFunInst RCo Expr
    | -- | Instantiation of a dependent function coercion at an expression.
      RCoInstR RCo Expr
    | -- | Instantiation of a coercion arrow coercion at a nominal coercion.
      RCoCoInst RCo Co
    | RCoRCoArrL RCo
    | RCoRCoArrR RCo
    | RCoRCoInst RCo RCo
    | -- | Representational field coercion extracted from pushing a representational coercion into a constructor.
      RCoField Nat Nat (List Ty) (List RArg) (List Expr) RCo
    | -- | Representational congruence of 'TSizeArr' (nominal predicate, representational codomain).
      RCoSizeArr Co RCo
    | -- | Representational codomain decomposition of 'TSizeArr'.
      RCoSizeArrCod RCo
    deriving (Eq, Show)

{- | Directed, non-symmetric sub-multiplicity witness for GHC's
@UnivCo SubMultProv@ (@a %1 -> b <: a %w -> b@). Kept outside 'Co' and 'RCo'
so that symmetry can never invert @TMultOne <: TMultMany@. See Note
[Graded multiplicities in Ty and SubMultCo].
-}
data SubMultCo
    = -- | Reflexive sub-multiplicity cast.
      SMCoRefl Ty
    | -- | One-way weakening: @TArr mode mf TMultOne a b <: TArr mode mf w a b@.
      SMCoOne TermMode Ty Ty Ty Ty
    | -- | Arrow congruence: contravariant domain, covariant codomain.
      SMCoArr TermMode Ty Ty SubMultCo SubMultCo
    | -- | Congruence under a universal quantifier. The body binds index 0.
      SMCoAll TermMode Ty Kind SubMultCo
    | -- | Congruence under a dependent function binder. The body binds index 0.
      SMCoPi TermMode RetVis Ty Ty SubMultCo
    | -- | Directed transitivity.
      SMCoTrans SubMultCo SubMultCo
    deriving (Eq, Show)

-- | True when a 'SubMultCo' is a single-head atomic coercion (neither reflexive nor transitive).
isAtomSubMult :: SubMultCo -> Bool
isAtomSubMult (SMCoRefl _) = False
isAtomSubMult (SMCoOne _ _ _ _ _) = True
isAtomSubMult (SMCoArr _ _ _ _ _) = True
isAtomSubMult (SMCoAll _ _ _ _) = True
isAtomSubMult (SMCoPi _ _ _ _ _) = True
isAtomSubMult (SMCoTrans _ _) = False

{- | Zero-bit directed size ordering evidence (GHC's 27 wired-in @size*#@
ordering combinators, with no symmetry rule).
-}
data SizeOrdEv
    = SOrdVar Nat
    | SOrdCast SizeOrdEv Co Co
    | SOrdReflLe SizeSort Ty
    | SOrdZeroLe Ty
    | SOrdUpLt Ty
    | SOrdTransLe SizeSort SizeOrdEv SizeOrdEv
    | SOrdTransLt SizeSort SizeOrdEv SizeOrdEv
    | SOrdTransLtLe SizeSort SizeOrdEv SizeOrdEv
    | SOrdTransLeLt SizeSort SizeOrdEv SizeOrdEv
    | SOrdLtToLe SizeOrdEv
    | SOrdUpMonoLe SizeOrdEv
    | SOrdUpMonoLt SizeOrdEv
    | SOrdLtUp SizeOrdEv
    | SOrdUpLe SizeOrdEv
    | SOrdMaxL Ty Ty
    | SOrdMaxR Ty Ty
    | SOrdMaxLubLe SizeOrdEv SizeOrdEv
    | SOrdMaxLubLt SizeSort SizeOrdEv SizeOrdEv
    | SOrdFinInf Ty
    | SOrdLeInf Ty
    | SOrdExtZeroLe Ty
    | SOrdFinMonoLe SizeOrdEv
    | SOrdFinUnpackLe SizeOrdEv
    | SOrdFinLt SizeOrdEv
    | SOrdFinUnpackLt SizeOrdEv
    | SOrdExtLtToLe SizeOrdEv
    | SOrdExtUpLe SizeOrdEv
    | SOrdExtLtToUpLe SizeOrdEv
    | SOrdExtMaxLubLe SizeOrdEv SizeOrdEv
    deriving (Eq, Show)

{- | Zero-bit directed size subtyping evidence (@SizeSub# a b@).
Has no symmetry rule.
-}
data SizeSubEv
    = SSubVar Nat
    | SubCast SizeSubEv Co
    | SubRefl Ty
    | SubTrans SizeSubEv SizeSubEv
    | SubFun TermMode Ty Ty SizeSubEv SizeSubEv
    | SubDelay SizeSort Ty Ty Ty Ty SizeOrdEv SizeSubEv
    deriving (Eq, Show)

-- | True when a 'SizeSubEv' is a single-head atomic subtyping witness (a value wrapper under 'ECoerceSize').
isAtomSizeSub :: SizeSubEv -> Bool
isAtomSizeSub (SSubVar _) = False
isAtomSizeSub (SubCast _ _) = False
isAtomSizeSub (SubRefl _) = False
isAtomSizeSub (SubTrans _ _) = False
isAtomSizeSub (SubFun _ _ _ _ _) = True
isAtomSizeSub (SubDelay _ _ _ _ _ _ _) = True

-- | One argument of 'RCoCon' or constructor evidence slot, tagged by its sort.
data RArg
    = -- | Nominal parameter: a nominal coercion.
      RANom Co
    | -- | Representational parameter: a representational coercion.
      RARep RCo
    | -- | Phantom parameter: any two types.
      RAPhant Ty Ty
    | -- | Zero-bit size ordering evidence.
      RASizeOrd SizeOrdEv
    | -- | Zero-bit size subtyping evidence.
      RASizeSub SizeSubEv
    deriving (Eq, Show)

{- | The kind of one argument of a constructor, in telescope order: an
existential type, an equation coercion, or a field. A construction carries
the list of its tags, so that the step relation and erasure apply its
arguments in telescope order without the signature. The typing rule ties
the tags to the telescope of the constructor ('slotOrder' in
"DHCore.Dep.Sig").
-}
data SlotTag
    = TagTy
    | TagTyK
    | TagTyArr
    | TagCo
    | TagTm
    | TagPrim
    deriving (Eq, Show)

-- | A field tag for each type of a list.
tagsTmTys :: List Ty -> List SlotTag
tagsTmTys [] = []
tagsTmTys (_ : ts) = TagTm : tagsTmTys ts

-- | Expressions.
data Expr
    = EVar Nat
    | EMatch MatchFlag
    | -- | Linear multiplicity literal expression (@One@).
      EMultOne
    | -- | Unrestricted multiplicity literal expression (@Many@).
      EMultMany
    | -- | Multiplicity product expression (@p * q@).
      EMultMul Expr Expr
    | -- | Zero size expression (@0 :: Size@).
      ESize0
    | -- | Successor size expression (@SizeUp i :: Size@).
      ESizeUp Expr
    | -- | Maximum size expression (@SizeMax i j :: Size@).
      ESizeMax Expr Expr
    | -- | Finite extended size expression (@Fin i :: ExtSize@).
      ESizeFin Expr
    | -- | Infinite extended size expression (@Infty :: ExtSize@).
      ESizeInfty
    | -- | An ordinary lambda: termination mode, multiplicity, domain type, body. The variable cannot occur in types.
      ELam TermMode Ty Ty Expr
    | -- | A retained lambda (@foreach@): termination mode, visibility, multiplicity, domain type, body.
      ELamR TermMode RetVis Ty Ty Expr
    | -- | Strict signed machine addition at an explicit target width.
      EIntAdd IntWidth Expr Expr
    | ESolo Expr
    | ECaseSolo Expr Expr
    | EApp Expr Expr
    | -- | A type lambda with termination mode and the kind of its variable.
      ETLam TermMode Kind Expr
    | ETApp Expr Ty
    | -- | A coercion lambda for @t1 ~ t2@.
      ECoLam Ty Ty Expr
    | ECoLamR Ty Ty Expr
    | -- | Declared package type, erased witness, and payload.
      EPack Ty Ty Expr
    | -- | Open a visible package at multiplicity @q@. In its body the payload is index 0 and the witness is index 1.
      EUnpackPack Ty Ty Ty Expr Expr
    | -- | Demand the lifted payload by an ordinary case. Its witness scopes over the arms.
      EUnpackCase Ty Expr Ty (List Expr)
    | -- | Demand two nested package payloads. Both witnesses scope over the alternatives.
      EUnpackNested Ty Expr Ty (List Expr)
    | -- | Open a package at multiplicity @q@: multiplicity, schema, scrutinee, result type, body.
      EUnpack Ty Ty Expr Ty Expr
    | EPrivateField Ty Expr Expr
    | -- | Case on a package occurrence. The arms bind the original field and real witness.
      EObservedCase Ty Expr Expr Ty (List Expr)
    | -- | Demand this occurrence with the witness of its recorded terminal.
      EObservedField Ty Expr Expr
    | ECoApp Expr Co
    | ECoAppR Expr RCo
    | ECast Expr Co
    | -- | Representational cast.
      ECastR Expr RCo
    | -- | Directed, non-symmetric sub-multiplicity cast.
      ESubMult Expr SubMultCo
    | -- | Zero-bit size ordering constraint lambda.
      ESizeOrdLam Ty Expr
    | -- | Zero-bit size subtyping constraint lambda.
      ESizeSubLam Ty Ty Expr
    | -- | Zero-bit size ordering constraint application.
      ESizeOrdApp Expr SizeOrdEv
    | -- | Zero-bit size subtyping constraint application.
      ESizeSubApp Expr SizeSubEv
    | -- | Coinductive delay introduction (@delay# @s @i @f g@).
      EDelay SizeSort Ty Ty Expr
    | -- | Coinductive delay elimination (@force# @j ev d@).
      EForce Ty SizeOrdEv Expr
    | -- | Directed, non-symmetric size subtyping cast (@coerceSize# ev e@).
      ECoerceSize Expr SizeSubEv
    | {- | A saturated constructor: datatype, constructor, type arguments
      (types and index terms), the tags of the telescope in order,
      existential types, a coercion for each equation, and fields. The
      three lists give the tagged slots in telescope order.
      -}
      ECon Nat Nat (List Ty) (List SlotTag) (List Ty) (List RArg) (List Expr)
    | {- | An ordinary match at scrutinee multiplicity @q@. Each alternative is
      a function of the slots of the telescope in order.
      -}
      ECase Ty Expr Ty (List Expr)
    | -- | Strict elimination of Matchability. Both arms use the outer context.
      ECaseMatch Expr Ty Expr Expr
    | {- | A retained match at scrutinee multiplicity @q@: multiplicity, the
      index @i@ of the alternatives, the scrutinee, a coercion
      @i ~ reflect scrutinee@, the result type and the alternatives.
      See Note [Retained matches] in "DHCore.Dep.Typing".
      -}
      ECaseR Ty Ty Expr Co Ty (List Expr)
    | {- | A strict primitive case. Each key has one branch. The final field
      is the default branch. Each branch binds the observed literal at index zero.
      -}
      ECaseLit Expr Ty (List PrimLit) (List Expr) Expr
    | -- | Local let-binding: multiplicity, binder type, right-hand side, body.
      ELet Ty Ty Expr Expr
    | EFix Ty Expr
    | ELit PrimLit
    | {- | A type in an expression position. It has no typing rule; it is the
      expression replacement of a type or coercion variable. See Note
      [Coherent replacements].
      -}
      ETy Ty
    | {- | An omitted alternative: the type @r@, with a coercion between two
      promoted constructors with different constructor indices. See Note
      [Omitted alternatives] in "DHCore.Dep.Typing".
      -}
      EAbsurd Ty Co
    deriving (Eq, Show)

{- | The replacements of a substitution: one for type positions, one for
coercion positions and one for expression positions. See Note
[Substitution with three replacements].
-}
data Repl = Repl Ty RArg Expr
    deriving (Eq, Show)

{- | The replacement for type positions. The substitution functions match
on the variable before the replacement, so that a substitution at another
variable reduces also for an unknown replacement.
-}
replTy :: Repl -> Ty
replTy (Repl t _ _) = t

-- | Read nominal evidence. A well-typed nominal occurrence must select 'RANom'.
replCo :: Repl -> Co
replCo (Repl _ (RANom k) _) = k
replCo (Repl _ (RARep _) _) = CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
replCo (Repl _ (RAPhant _ _) _) = CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
replCo (Repl _ (RASizeOrd _) _) = CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
replCo (Repl _ (RASizeSub _) _) = CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))

-- | Only the representational projection can recover a representational witness.
replRCo :: Repl -> RCo
replRCo (Repl _ (RANom k) _) = RCoSub k
replRCo (Repl _ (RARep r) _) = r
replRCo (Repl _ (RAPhant _ _) _) = RCoSub (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
replRCo (Repl _ (RASizeOrd _) _) = RCoSub (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
replRCo (Repl _ (RASizeSub _) _) = RCoSub (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))

-- | Read size ordering evidence from a replacement.
replSizeOrd :: Repl -> SizeOrdEv
replSizeOrd (Repl _ (RASizeOrd ev) _) = ev
replSizeOrd (Repl _ (RANom _) _) = SOrdReflLe SortSize TSize0
replSizeOrd (Repl _ (RARep _) _) = SOrdReflLe SortSize TSize0
replSizeOrd (Repl _ (RAPhant _ _) _) = SOrdReflLe SortSize TSize0
replSizeOrd (Repl _ (RASizeSub _) _) = SOrdReflLe SortSize TSize0

-- | Read size subtyping evidence from a replacement.
replSizeSub :: Repl -> SizeSubEv
replSizeSub (Repl _ (RASizeSub ev) _) = ev
replSizeSub (Repl _ (RANom _) _) = SubRefl TSize
replSizeSub (Repl _ (RARep _) _) = SubRefl TSize
replSizeSub (Repl _ (RAPhant _ _) _) = SubRefl TSize
replSizeSub (Repl _ (RASizeOrd _) _) = SubRefl TSize

-- | The replacement for expression positions.
replE :: Repl -> Expr
replE (Repl _ _ e) = e

-- | Shift each replacement.
shiftRepl :: Nat -> Repl -> Repl
shiftRepl c (Repl t k e) = Repl (shiftTy c t) (shiftRArg c k) (shiftE c e)

-- | Substitute into each replacement.
substRepl :: Nat -> Repl -> Repl -> Repl
substRepl c s (Repl t k e) = Repl (substTy c s t) (substRArg c s k) (substE c s e)

{- | The replacements for a type variable: the canonical expression of the
type, its 'reflect' at type positions, and a dummy coercion. See Note [Type
variables in expressions].
-}
typeRepl :: Ty -> Repl
typeRepl t = Repl (reflect (unreflect t)) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t)

{- | Coherent replacements: the 'reflect' of an expression at type
positions. 'termRepl', 'typeRepl' and 'coerRepl' have this form, by
definition. See Note [Coherent replacements].
-}
cohRepl :: Co -> Expr -> Repl
cohRepl k e = Repl (reflect e) (RANom k) e

-- | Use the reflected expression and evidence at its own role.
cohEvidence :: RArg -> Expr -> Repl
cohEvidence k e = Repl (reflect e) k e

-- | The three replacements for one representational coercion binder.
repRepl :: RCo -> Repl
repRepl r = Repl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (RARep r) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))

-- | The replacements for one size ordering evidence binder.
sizeOrdRepl :: SizeOrdEv -> Repl
sizeOrdRepl ev = Repl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (RASizeOrd ev) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))

-- | The replacements for one size subtyping evidence binder.
sizeSubRepl :: SizeSubEv -> Repl
sizeSubRepl ev = Repl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (RASizeSub ev) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))

-- | Instantiate the pointwise body of 'SubDelay' at size @j@ and ordering evidence @ev@.
instSizeSubDelay :: SizeSubEv -> Ty -> SizeOrdEv -> SizeSubEv
instSizeSubDelay pw j ev = substSizeSub Zero (sizeOrdRepl ev) (substSizeSub (Succ Zero) (shiftRepl Zero (typeRepl j)) pw)

-- | Weaken the evidence for each binder crossed by a parameter substitution.
shiftEvidenceN :: Nat -> RArg -> RArg
shiftEvidenceN Zero k = k
shiftEvidenceN (Succ n) k = shiftRArg Zero (shiftEvidenceN n k)

-- | The replacements for a term variable: its 'reflect' and the expression.
termRepl :: Expr -> Repl
termRepl e = Repl (reflect e) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) e

-- | Open the witness under the payload binder, then substitute the payload.
openPackBody :: Ty -> Expr -> Expr -> Expr
openPackBody w payload body =
    substE Zero (termRepl payload) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) body)

-- | Substitute a real witness under the field binder, then its independent occurrence.
openPackArms :: Ty -> Expr -> List Expr -> List Expr
openPackArms w later arms = substEs Zero (termRepl later) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms)

-- | The replacements for a coercion variable.
coerRepl :: Co -> Repl
coerRepl k =
    Repl
        (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
        (RANom k)
        (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))

-- | Make a gap for a new variable at position @c@ in a kind.
shiftKind :: Nat -> Kind -> Kind
shiftKind _ KType = KType
shiftKind _ (KUnboxed rep) = KUnboxed rep
shiftKind c (KTy a) = KTy (shiftTy c a)
shiftKind c (KFun m k1 k2) = KFun (shiftTy c m) (shiftKind c k1) (shiftKind (Succ c) k2)
shiftKind c (KCoFun t1 t2 k) = KCoFun (shiftTy c t1) (shiftTy c t2) (shiftKind (Succ c) k)

-- | Substitute at position @c@ in a kind.
substKind :: Nat -> Repl -> Kind -> Kind
substKind _ _ KType = KType
substKind _ _ (KUnboxed rep) = KUnboxed rep
substKind c s (KTy a) = KTy (substTy c s a)
substKind c s (KFun m k1 k2) = KFun (substTy c s m) (substKind c s k1) (substKind (Succ c) (shiftRepl Zero s) k2)
substKind c s (KCoFun t1 t2 k) = KCoFun (substTy c s t1) (substTy c s t2) (substKind (Succ c) (shiftRepl Zero s) k)

-- | Make a gap for a new variable at position @c@ in a type.
shiftTy :: Nat -> Ty -> Ty
shiftTy _ TMatchability = TMatchability
shiftTy _ TMultiplicity = TMultiplicity
shiftTy _ TMultOne = TMultOne
shiftTy _ TMultMany = TMultMany
shiftTy c (TMultMul p q) = TMultMul (shiftTy c p) (shiftTy c q)
shiftTy _ TSize = TSize
shiftTy _ TExtSize = TExtSize
shiftTy _ TSize0 = TSize0
shiftTy c (TSizeUp i) = TSizeUp (shiftTy c i)
shiftTy c (TSizeMax i j) = TSizeMax (shiftTy c i) (shiftTy c j)
shiftTy c (TSizeFin i) = TSizeFin (shiftTy c i)
shiftTy _ TSizeInfty = TSizeInfty
shiftTy c (TSizeLt s i j) = TSizeLt s (shiftTy c i) (shiftTy c j)
shiftTy c (TSizeLe s i j) = TSizeLe s (shiftTy c i) (shiftTy c j)
shiftTy c (TSizeSub a b) = TSizeSub (shiftTy c a) (shiftTy c b)
shiftTy c (TDelayed s i f) = TDelayed s (shiftTy c i) (shiftTy c f)
shiftTy c (TSizeArr p b) = TSizeArr (shiftTy c p) (shiftTy c b)
shiftTy c (TVar x) = TVar (shiftVar c x)
shiftTy c (TArr tm mf pi a b) = TArr tm (shiftTy c mf) (shiftTy c pi) (shiftTy c a) (shiftTy c b)
shiftTy c (TAll tm mf k b) = TAll tm (shiftTy c mf) (shiftKind c k) (shiftTy (Succ c) b)
shiftTy c (TExists flag k b) = TExists flag (shiftKind c k) (shiftTy (Succ c) b)
shiftTy c (TPi tm vis pi a b) = TPi tm vis (shiftTy c pi) (shiftTy c a) (shiftTy (Succ c) b)
shiftTy c (TCoArr t1 t2 b) = TCoArr (shiftTy c t1) (shiftTy c t2) (shiftTy (Succ c) b)
shiftTy c (TCoArrR t1 t2 b) = TCoArrR (shiftTy c t1) (shiftTy c t2) (shiftTy (Succ c) b)
shiftTy c (THidden p) = THidden (shiftE c p)
shiftTy c (TFam f args) = TFam f (shiftTys c args)
shiftTy _ (TCon d) = TCon d
shiftTy _ (TPrim p) = TPrim p
shiftTy c (TSolo a) = TSolo (shiftTy c a)
shiftTy c (TApp f a) = TApp (shiftTy c f) (shiftTy c a)
shiftTy c (TCast t kco) = TCast (shiftTy c t) (shiftKCo c kco)
shiftTy c (TCApp f co) = TCApp (shiftTy c f) (shiftCo c co)
shiftTy c (TPro d i ts fs) = TPro d i (shiftTys c ts) (shiftTys c fs)
shiftTy c (TTm e) = TTm (shiftE c e)

-- | 'shiftTy' on each type of a list.
shiftTys :: Nat -> List Ty -> List Ty
shiftTys _ [] = []
shiftTys c (t : ts) = shiftTy c t : shiftTys c ts

-- | The result of a substitution at one variable occurrence.
substVar :: Repl -> Maybe Nat -> Ty
substVar _ (Just y) = TVar y
substVar s Nothing = replTy s

{- | Substitute the replacements @s@ for the variable at position @c@ in a
type, and remove @c@ from the scope. See Note [Substitution with three
replacements].
-}
substTy :: Nat -> Repl -> Ty -> Ty
substTy _ _ TMatchability = TMatchability
substTy _ _ TMultiplicity = TMultiplicity
substTy _ _ TMultOne = TMultOne
substTy _ _ TMultMany = TMultMany
substTy c s (TMultMul p q) = TMultMul (substTy c s p) (substTy c s q)
substTy _ _ TSize = TSize
substTy _ _ TExtSize = TExtSize
substTy _ _ TSize0 = TSize0
substTy c s (TSizeUp i) = TSizeUp (substTy c s i)
substTy c s (TSizeMax i j) = TSizeMax (substTy c s i) (substTy c s j)
substTy c s (TSizeFin i) = TSizeFin (substTy c s i)
substTy _ _ TSizeInfty = TSizeInfty
substTy c s (TSizeLt sz i j) = TSizeLt sz (substTy c s i) (substTy c s j)
substTy c s (TSizeLe sz i j) = TSizeLe sz (substTy c s i) (substTy c s j)
substTy c s (TSizeSub a b) = TSizeSub (substTy c s a) (substTy c s b)
substTy c s (TDelayed sz i f) = TDelayed sz (substTy c s i) (substTy c s f)
substTy c s (TSizeArr p b) = TSizeArr (substTy c s p) (substTy c s b)
substTy c s (TVar x) = substVar s (thick c x)
substTy c s (TArr tm mf pi a b) = TArr tm (substTy c s mf) (substTy c s pi) (substTy c s a) (substTy c s b)
substTy c s (TAll tm mf k b) = TAll tm (substTy c s mf) (substKind c s k) (substTy (Succ c) (shiftRepl Zero s) b)
substTy c s (TExists flag k b) = TExists flag (substKind c s k) (substTy (Succ c) (shiftRepl Zero s) b)
substTy c s (TPi tm vis pi a b) =
    TPi tm vis (substTy c s pi) (substTy c s a) (substTy (Succ c) (shiftRepl Zero s) b)
substTy c s (TCoArr t1 t2 b) =
    TCoArr
        (substTy c s t1)
        (substTy c s t2)
        (substTy (Succ c) (shiftRepl Zero s) b)
substTy c s (TCoArrR t1 t2 b) =
    TCoArrR
        (substTy c s t1)
        (substTy c s t2)
        (substTy (Succ c) (shiftRepl Zero s) b)
substTy c s (THidden p) = THidden (substE c s p)
substTy c s (TFam f args) = TFam f (substTys c s args)
substTy _ _ (TCon d) = TCon d
substTy _ _ (TPrim p) = TPrim p
substTy c s (TSolo a) = TSolo (substTy c s a)
substTy c s (TApp f a) = TApp (substTy c s f) (substTy c s a)
substTy c s (TCast t kco) = TCast (substTy c s t) (substKCo c s kco)
substTy c s (TCApp f co) = TCApp (substTy c s f) (substCo c s co)
substTy c s (TPro d i ts fs) = TPro d i (substTys c s ts) (substTys c s fs)
substTy c s (TTm e) = TTm (substE c s e)

-- | 'substTy' on each type of a list.
substTys :: Nat -> Repl -> List Ty -> List Ty
substTys _ _ [] = []
substTys c s (t : ts) = substTy c s t : substTys c s ts

{- | Instantiate the bound type variable of a body: @instTy b s@ is @b@
with the type @s@ for index 0, with the replacements of 'typeRepl'.
-}
instTy :: Ty -> Ty -> Ty
instTy b t = substTy Zero (Repl (reflect (unreflect t)) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t)) b

-- | Instantiate the bound type variable of a kind with a type.
instKind :: Kind -> Ty -> Kind
instKind k t = substKind Zero (Repl (reflect (unreflect t)) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t)) k

-- | Instantiate the bound coercion variable of a kind with a nominal coercion.
instKindCo :: Kind -> Co -> Kind
instKindCo k co =
    substKind
        Zero
        ( Repl
            (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
            (RANom co)
            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
        )
        k

{- | Transport the bound variable at de Bruijn index 0 from the target kind of
@kco@ back to its source kind @k@, for use under a binder in 'CoAllD',
'RCoAllD', and 'KCoFun'. Every branch erases to @UVar Zero@.
-}
castKindVar :: Kind -> KCo -> Ty
castKindVar KType _ = TVar Zero
castKindVar (KUnboxed _) _ = TVar Zero
castKindVar (KTy _) kco = TTm (ECast (EVar Zero) (CoSym (CoKindDom (shiftKCo Zero kco))))
castKindVar (KFun _ _ _) kco = TCast (TVar Zero) (KCoSym (shiftKCo Zero kco))
castKindVar (KCoFun _ _ _) kco = TCast (TVar Zero) (KCoSym (shiftKCo Zero kco))

{- | Adjust the right-hand body of 'CoAllD' and 'RCoAllD' from @EType k1 : g@ to
@EType k2 : g@. A reflexive kind coercion ('KCoRefl') leaves the body untouched.
-}
adjustAllBody :: Kind -> KCo -> Ty -> Ty
adjustAllBody _ (KCoRefl _) b2 = b2
adjustAllBody k1 kco b2 = instTy (shiftTy (Succ Zero) b2) (castKindVar k1 kco)

{- | Adjust the right-hand codomain kind of 'KCoFun' from @EType k1a : g@ to
@EType k2a : g@. A reflexive domain kind coercion ('KCoRefl') leaves the codomain untouched.
-}
adjustFunBody :: Kind -> KCo -> Kind -> Kind
adjustFunBody _ (KCoRefl _) k2b = k2b
adjustFunBody k1a kc1 k2b = instKind (shiftKind (Succ Zero) k2b) (castKindVar k1a kc1)

-- | Instantiate the bound type variable of an expression with a type.
instTyE :: Expr -> Ty -> Expr
instTyE b t = substE Zero (typeRepl t) b

-- | Instantiate the bound term variable of an expression with an expression.
instTmE :: Expr -> Expr -> Expr
instTmE b e = substE Zero (termRepl e) b

-- | Instantiate the bound nominal coercion variable of an expression with a coercion.
instCoE :: Expr -> Co -> Expr
instCoE b k = substE Zero (coerRepl k) b

{- | Adjust a right-hand term body under a term binder from domain @a1@ to
domain @a2@ along @ca : a1 ~ a2@.
-}
adjustLamBody :: Co -> Expr -> Expr
adjustLamBody ca e = instTmE (shiftE (Succ Zero) e) (ECast (EVar Zero) (CoSym (shiftCo Zero ca)))

{- | Adjust a right-hand term body under a type binder from kind @k1@ to
kind @k2@ along @kco : k1 ~ k2@. A reflexive kind coercion ('KCoRefl') leaves
the body untouched.
-}
adjustTLamBody :: Kind -> KCo -> Expr -> Expr
adjustTLamBody _ (KCoRefl _) e = e
adjustTLamBody k1 kco e = instTyE (shiftE (Succ Zero) e) (castKindVar k1 kco)

{- | Adjust a right-hand term body under a nominal coercion binder from
@ECoer t1 s1 : g@ to @ECoer t2 s2 : g@.
-}
adjustCoLamBody :: Co -> Co -> Expr -> Expr
adjustCoLamBody e1 e2 e = instCoE (shiftE (Succ Zero) e) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))

{- | Adjust a right-hand recursive body of 'EFix' from type @a1@ to type @a2@
along @ca : a1 ~ a2@. The bound self-variable casts back to @a1@ and the body
casts forward to @a2@.
-}
adjustFixBody :: Co -> Expr -> Expr
adjustFixBody ca e = ECast (adjustLamBody ca e) (shiftCo Zero ca)

{- | Remove the bound variable of a body that does not mention it. The
replacements are junk; see the rules 'DHCore.Dep.Typing.TyLam' and
'DHCore.Dep.Typing.TyLet', which check that the variable is fresh.
-}
lowerTy :: Ty -> Ty
lowerTy b =
    substTy
        Zero
        ( Repl
            (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
            (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
        )
        b

-- | Instantiate the bound coercion variable of a body with a coercion.
instCo :: Ty -> Co -> Ty
instCo b k =
    substTy
        Zero
        ( Repl
            (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
            (RANom k)
            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
        )
        b

-- | Instantiate a representational binder in a type.
instRCo :: Ty -> RCo -> Ty
instRCo b r = substTy Zero (repRepl r) b

-- | Instantiate the bound type variable of a 'SubMultCo' with a type.
instSubMultCo :: SubMultCo -> Ty -> SubMultCo
instSubMultCo sc t = substSubMultCo Zero (typeRepl t) sc

-- | Instantiate the bound term variable of a 'SubMultCo' with an expression.
instTmSubMultCo :: SubMultCo -> Expr -> SubMultCo
instTmSubMultCo sc e = substSubMultCo Zero (termRepl e) sc

{- | Instantiate the bound term variable of a body with an expression: its
'reflect' at type positions, and the expression in expressions.
-}
instTm :: Ty -> Expr -> Ty
instTm b e = substTy Zero (Repl (reflect e) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) e) b

-- | Make a gap for a new variable at position @c@ in a coercion.
shiftCo :: Nat -> Co -> Co
shiftCo c (CoVar x) = CoVar (shiftVar c x)
shiftCo c (CoRefl t) = CoRefl (shiftTy c t)
shiftCo c (CoSym k) = CoSym (shiftCo c k)
shiftCo c (CoTrans k1 k2) = CoTrans (shiftCo c k1) (shiftCo c k2)
shiftCo c (CoFamily f i ts as) = CoFamily f i (shiftTys c ts) (shiftTys c as)
shiftCo c (CoFamilyCong f cs) = CoFamilyCong f (shiftCos c cs)
shiftCo c (CoCon d ks) = CoCon d (shiftCos c ks)
shiftCo c (CoApp c1 c2) = CoApp (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoCApp c0 c1 c2) = CoCApp (shiftCo c c0) (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoAppL co) = CoAppL (shiftCo c co)
shiftCo c (CoAppR co) = CoAppR (shiftCo c co)
shiftCo c (CoPro d i ts ks) = CoPro d i (shiftTys c ts) (shiftCos c ks)
shiftCo c (CoStep e e') = CoStep (shiftE c e) (shiftE c e')
shiftCo c (CoNth k co) = CoNth k (shiftCo c co)
shiftCo c (CoCaseR q i k1 k2 r s0 ks) = CoCaseR (shiftTy c q) (shiftCo c i) (shiftCo c k1) (shiftCo c k2) (shiftCo c r) (shiftCo c s0) (shiftCos c ks)
shiftCo c (CoCase q r s0 ks) = CoCase (shiftTy c q) (shiftCo c r) (shiftCo c s0) (shiftCos c ks)
shiftCo c (CoCall f ks) = CoCall (shiftE c f) (shiftCos c ks)
shiftCo c (CoFunExt d f g p) = CoFunExt d (shiftTy c f) (shiftTy c g) (shiftE c p)
shiftCo c (CoFieldR j k xs kos es rco) = CoFieldR j k (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftRCo c rco)
shiftCo c (CoCoArrL rco) = CoCoArrL (shiftRCo c rco)
shiftCo c (CoCoArrR rco) = CoCoArrR (shiftRCo c rco)
shiftCo c (CoKindDom kco) = CoKindDom (shiftKCo c kco)
shiftCo c (CoMultMul c1 c2) = CoMultMul (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoSelMult co) = CoSelMult (shiftCo c co)
shiftCo c (CoSelMultR rco) = CoSelMultR (shiftRCo c rco)
shiftCo c (CoSizeUp co) = CoSizeUp (shiftCo c co)
shiftCo c (CoSizeUpDom co) = CoSizeUpDom (shiftCo c co)
shiftCo c (CoSizeMax c1 c2) = CoSizeMax (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoSizeFin co) = CoSizeFin (shiftCo c co)
shiftCo c (CoSizeFinDom co) = CoSizeFinDom (shiftCo c co)
shiftCo c (CoSizeLt s c1 c2) = CoSizeLt s (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoSizeLe s c1 c2) = CoSizeLe s (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoSizeOrdL co) = CoSizeOrdL (shiftCo c co)
shiftCo c (CoSizeOrdR co) = CoSizeOrdR (shiftCo c co)
shiftCo c (CoSizeSub c1 c2) = CoSizeSub (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoSizeSubL co) = CoSizeSubL (shiftCo c co)
shiftCo c (CoSizeSubR co) = CoSizeSubR (shiftCo c co)
shiftCo c (CoDelayed s c1 c2) = CoDelayed s (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoDelayedSize rco) = CoDelayedSize (shiftRCo c rco)
shiftCo c (CoDelayedFn rco) = CoDelayedFn (shiftRCo c rco)
shiftCo c (CoSizeArr c1 c2) = CoSizeArr (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoSizeArrDom rco) = CoSizeArrDom (shiftRCo c rco)
shiftCo c (CoSizeArrCod co) = CoSizeArrCod (shiftCo c co)
shiftCo c (CoArr tm mf cpi c1 c2) = CoArr tm (shiftTy c mf) (shiftCo c cpi) (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoAll tm mf k co) = CoAll tm (shiftTy c mf) (shiftKind c k) (shiftCo (Succ c) co)
shiftCo c (CoAllD tm cm kco cb) = CoAllD tm (shiftCo c cm) (shiftKCo c kco) (shiftCo (Succ c) cb)
shiftCo c (CoExists flag co) = CoExists flag (shiftCo c co)
shiftCo c (CoPi tm vl vr pi a co) = CoPi tm vl vr (shiftTy c pi) (shiftTy c a) (shiftCo (Succ c) co)
shiftCo c (CoPiD tm vl vr cpi c1 c2) = CoPiD tm vl vr (shiftCo c cpi) (shiftCo c c1) (shiftCo (Succ c) c2)
shiftCo c (CoCoArr e1 e2 b) = CoCoArr (shiftCo c e1) (shiftCo c e2) (shiftCo (Succ c) b)
shiftCo c (CoPiDom co) = CoPiDom (shiftCo c co)
shiftCo c (CoDom co) = CoDom (shiftCo c co)
shiftCo c (CoCod co) = CoCod (shiftCo c co)
shiftCo c (CoInst co arg) = CoInst (shiftCo c co) (shiftCo c arg)
shiftCo c (CoInstR co arg) = CoInstR (shiftCo c co) (shiftCo c arg)
shiftCo c (CoCoInst co c1 c2) = CoCoInst (shiftCo c co) (shiftCo c c1) (shiftCo c c2)
shiftCo c (CoGReflFun t kco) = CoGReflFun (shiftTy c t) (shiftKCo c kco)
shiftCo c (CoGRefl t co) = CoGRefl (shiftTy c t) (shiftCo c co)
shiftCo c (CoLam tm pi ca cb) = CoLam tm (shiftTy c pi) (shiftCo c ca) (shiftCo (Succ c) cb)
shiftCo c (CoLamR tm vl vr pi ca cb) = CoLamR tm vl vr (shiftTy c pi) (shiftCo c ca) (shiftCo (Succ c) cb)
shiftCo c (CoTLam tm kco cb) = CoTLam tm (shiftKCo c kco) (shiftCo (Succ c) cb)
shiftCo c (CoCoLam e1 e2 cb) = CoCoLam (shiftCo c e1) (shiftCo c e2) (shiftCo (Succ c) cb)
shiftCo c (CoFix ca cb) = CoFix (shiftCo c ca) (shiftCo (Succ c) cb)
shiftCo c (CoLet pi ca ce cb) = CoLet (shiftTy c pi) (shiftCo c ca) (shiftCo c ce) (shiftCo (Succ c) cb)
shiftCo c (CoAbsurd r c1 c2) = CoAbsurd (shiftCo c r) (shiftCo c c1) (shiftCo c c2)

-- | 'shiftCo' on each coercion of a list.
shiftCos :: Nat -> List Co -> List Co
shiftCos _ [] = []
shiftCos c (k : ks) = shiftCo c k : shiftCos c ks

-- | The result of a substitution at one coercion variable occurrence.
substCoVar :: Repl -> Maybe Nat -> Co
substCoVar _ (Just y) = CoVar y
substCoVar s Nothing = replCo s

-- | 'substTy' for a coercion.
substCo :: Nat -> Repl -> Co -> Co
substCo c s (CoVar x) = substCoVar s (thick c x)
substCo c s (CoRefl t) = CoRefl (substTy c s t)
substCo c s (CoSym k) = CoSym (substCo c s k)
substCo c s (CoTrans k1 k2) = CoTrans (substCo c s k1) (substCo c s k2)
substCo c s (CoFamily f i ts as) = CoFamily f i (substTys c s ts) (substTys c s as)
substCo c s (CoFamilyCong f cs) = CoFamilyCong f (substCos c s cs)
substCo c s (CoCon d ks) = CoCon d (substCos c s ks)
substCo c s (CoApp c1 c2) = CoApp (substCo c s c1) (substCo c s c2)
substCo c s (CoCApp c0 c1 c2) = CoCApp (substCo c s c0) (substCo c s c1) (substCo c s c2)
substCo c s (CoAppL co) = CoAppL (substCo c s co)
substCo c s (CoAppR co) = CoAppR (substCo c s co)
substCo c s (CoPro d i ts ks) = CoPro d i (substTys c s ts) (substCos c s ks)
substCo c s (CoStep e e') = CoStep (substE c s e) (substE c s e')
substCo c s (CoNth k co) = CoNth k (substCo c s co)
substCo c s (CoCaseR q i k1 k2 r s0 ks) = CoCaseR (substTy c s q) (substCo c s i) (substCo c s k1) (substCo c s k2) (substCo c s r) (substCo c s s0) (substCos c s ks)
substCo c s (CoCase q r s0 ks) = CoCase (substTy c s q) (substCo c s r) (substCo c s s0) (substCos c s ks)
substCo c s (CoCall f ks) = CoCall (substE c s f) (substCos c s ks)
substCo c s (CoFunExt d f g p) = CoFunExt d (substTy c s f) (substTy c s g) (substE c s p)
substCo c s (CoFieldR j k xs kos es rco) = CoFieldR j k (substTys c s xs) (substRArgs c s kos) (substEs c s es) (substRCo c s rco)
substCo c s (CoCoArrL rco) = CoCoArrL (substRCo c s rco)
substCo c s (CoCoArrR rco) = CoCoArrR (substRCo c s rco)
substCo c s (CoKindDom kco) = CoKindDom (substKCo c s kco)
substCo c s (CoMultMul c1 c2) = CoMultMul (substCo c s c1) (substCo c s c2)
substCo c s (CoSelMult co) = CoSelMult (substCo c s co)
substCo c s (CoSelMultR rco) = CoSelMultR (substRCo c s rco)
substCo c s (CoSizeUp co) = CoSizeUp (substCo c s co)
substCo c s (CoSizeUpDom co) = CoSizeUpDom (substCo c s co)
substCo c s (CoSizeMax c1 c2) = CoSizeMax (substCo c s c1) (substCo c s c2)
substCo c s (CoSizeFin co) = CoSizeFin (substCo c s co)
substCo c s (CoSizeFinDom co) = CoSizeFinDom (substCo c s co)
substCo c s (CoSizeLt sz c1 c2) = CoSizeLt sz (substCo c s c1) (substCo c s c2)
substCo c s (CoSizeLe sz c1 c2) = CoSizeLe sz (substCo c s c1) (substCo c s c2)
substCo c s (CoSizeOrdL co) = CoSizeOrdL (substCo c s co)
substCo c s (CoSizeOrdR co) = CoSizeOrdR (substCo c s co)
substCo c s (CoSizeSub c1 c2) = CoSizeSub (substCo c s c1) (substCo c s c2)
substCo c s (CoSizeSubL co) = CoSizeSubL (substCo c s co)
substCo c s (CoSizeSubR co) = CoSizeSubR (substCo c s co)
substCo c s (CoDelayed sz c1 c2) = CoDelayed sz (substCo c s c1) (substCo c s c2)
substCo c s (CoDelayedSize rco) = CoDelayedSize (substRCo c s rco)
substCo c s (CoDelayedFn rco) = CoDelayedFn (substRCo c s rco)
substCo c s (CoSizeArr c1 c2) = CoSizeArr (substCo c s c1) (substCo c s c2)
substCo c s (CoSizeArrDom rco) = CoSizeArrDom (substRCo c s rco)
substCo c s (CoSizeArrCod co) = CoSizeArrCod (substCo c s co)
substCo c s (CoArr tm mf cpi c1 c2) = CoArr tm (substTy c s mf) (substCo c s cpi) (substCo c s c1) (substCo c s c2)
substCo c s (CoAll tm mf k co) = CoAll tm (substTy c s mf) (substKind c s k) (substCo (Succ c) (shiftRepl Zero s) co)
substCo c s (CoAllD tm cm kco cb) = CoAllD tm (substCo c s cm) (substKCo c s kco) (substCo (Succ c) (shiftRepl Zero s) cb)
substCo c s (CoExists flag co) = CoExists flag (substCo c s co)
substCo c s (CoPi tm vl vr pi a co) = CoPi tm vl vr (substTy c s pi) (substTy c s a) (substCo (Succ c) (shiftRepl Zero s) co)
substCo c s (CoPiD tm vl vr cpi c1 c2) = CoPiD tm vl vr (substCo c s cpi) (substCo c s c1) (substCo (Succ c) (shiftRepl Zero s) c2)
substCo c s (CoCoArr e1 e2 b) = CoCoArr (substCo c s e1) (substCo c s e2) (substCo (Succ c) (shiftRepl Zero s) b)
substCo c s (CoPiDom co) = CoPiDom (substCo c s co)
substCo c s (CoDom co) = CoDom (substCo c s co)
substCo c s (CoCod co) = CoCod (substCo c s co)
substCo c s (CoInst co arg) = CoInst (substCo c s co) (substCo c s arg)
substCo c s (CoInstR co arg) = CoInstR (substCo c s co) (substCo c s arg)
substCo c s (CoCoInst co c1 c2) = CoCoInst (substCo c s co) (substCo c s c1) (substCo c s c2)
substCo c s (CoGReflFun t kco) = CoGReflFun (substTy c s t) (substKCo c s kco)
substCo c s (CoGRefl t co) = CoGRefl (substTy c s t) (substCo c s co)
substCo c s (CoLam tm pi ca cb) = CoLam tm (substTy c s pi) (substCo c s ca) (substCo (Succ c) (shiftRepl Zero s) cb)
substCo c s (CoLamR tm vl vr pi ca cb) = CoLamR tm vl vr (substTy c s pi) (substCo c s ca) (substCo (Succ c) (shiftRepl Zero s) cb)
substCo c s (CoTLam tm kco cb) = CoTLam tm (substKCo c s kco) (substCo (Succ c) (shiftRepl Zero s) cb)
substCo c s (CoCoLam e1 e2 cb) = CoCoLam (substCo c s e1) (substCo c s e2) (substCo (Succ c) (shiftRepl Zero s) cb)
substCo c s (CoFix ca cb) = CoFix (substCo c s ca) (substCo (Succ c) (shiftRepl Zero s) cb)
substCo c s (CoLet pi ca ce cb) = CoLet (substTy c s pi) (substCo c s ca) (substCo c s ce) (substCo (Succ c) (shiftRepl Zero s) cb)
substCo c s (CoAbsurd r c1 c2) = CoAbsurd (substCo c s r) (substCo c s c1) (substCo c s c2)

-- | 'substCo' on each coercion of a list.
substCos :: Nat -> Repl -> List Co -> List Co
substCos _ _ [] = []
substCos c s (k : ks) = substCo c s k : substCos c s ks

-- | Make a gap for a new variable at position @c@ in a kind coercion.
shiftKCo :: Nat -> KCo -> KCo
shiftKCo c (KCoRefl k) = KCoRefl (shiftKind c k)
shiftKCo c (KCoSym kc) = KCoSym (shiftKCo c kc)
shiftKCo c (KCoTrans kc1 kc2) = KCoTrans (shiftKCo c kc1) (shiftKCo c kc2)
shiftKCo c (KCoTy co) = KCoTy (shiftCo c co)
shiftKCo c (KCoFunK cm kc1 kc2) = KCoFunK (shiftCo c cm) (shiftKCo c kc1) (shiftKCo (Succ c) kc2)
shiftKCo c (KCoCoFun e1 e2 kc) = KCoCoFun (shiftCo c e1) (shiftCo c e2) (shiftKCo (Succ c) kc)
shiftKCo c (KCoAllDom rco) = KCoAllDom (shiftRCo c rco)

-- | 'substTy' for a kind coercion.
substKCo :: Nat -> Repl -> KCo -> KCo
substKCo c s (KCoRefl k) = KCoRefl (substKind c s k)
substKCo c s (KCoSym kc) = KCoSym (substKCo c s kc)
substKCo c s (KCoTrans kc1 kc2) = KCoTrans (substKCo c s kc1) (substKCo c s kc2)
substKCo c s (KCoTy co) = KCoTy (substCo c s co)
substKCo c s (KCoFunK cm kc1 kc2) = KCoFunK (substCo c s cm) (substKCo c s kc1) (substKCo (Succ c) (shiftRepl Zero s) kc2)
substKCo c s (KCoCoFun e1 e2 kc) = KCoCoFun (substCo c s e1) (substCo c s e2) (substKCo (Succ c) (shiftRepl Zero s) kc)
substKCo c s (KCoAllDom rco) = KCoAllDom (substRCo c s rco)

-- | Make a gap for a new variable at position @c@ in a representational coercion.
shiftRCo :: Nat -> RCo -> RCo
shiftRCo c (RCoVar x) = RCoVar (shiftVar c x)
shiftRCo c (RCoRefl t) = RCoRefl (shiftTy c t)
shiftRCo c (RCoSym r) = RCoSym (shiftRCo c r)
shiftRCo c (RCoTrans r1 r2) = RCoTrans (shiftRCo c r1) (shiftRCo c r2)
shiftRCo c (RCoSub co) = RCoSub (shiftCo c co)
shiftRCo c (RCoNew d ts) = RCoNew d (shiftTys c ts)
shiftRCo c (RCoArr tm mf cpi r1 r2) = RCoArr tm (shiftTy c mf) (shiftCo c cpi) (shiftRCo c r1) (shiftRCo c r2)
shiftRCo c (RCoAll tm mf k r) = RCoAll tm (shiftTy c mf) (shiftKind c k) (shiftRCo (Succ c) r)
shiftRCo c (RCoAllD tm cm kco r) = RCoAllD tm (shiftCo c cm) (shiftKCo c kco) (shiftRCo (Succ c) r)
shiftRCo c (RCoReplay a b orig cur) = RCoReplay (shiftTy c a) (shiftTy c b) (shiftE c orig) (shiftE c cur)
shiftRCo c (RCoPackPush l r p co) = RCoPackPush (shiftTy c l) (shiftTy c r) (shiftE c p) (shiftRCo c co)
shiftRCo c (RCoExists flag r) = RCoExists flag (shiftRCo c r)
shiftRCo c (RCoPi tm vl vr pi a r) = RCoPi tm vl vr (shiftTy c pi) (shiftTy c a) (shiftRCo (Succ c) r)
shiftRCo c (RCoPiD tm vl vr cpi c1 r2) = RCoPiD tm vl vr (shiftCo c cpi) (shiftCo c c1) (shiftRCo (Succ c) r2)
shiftRCo c (RCoCon d rargs) = RCoCon d (shiftRArgs c rargs)
shiftRCo c (RCoApp r co) = RCoApp (shiftRCo c r) (shiftCo c co)
shiftRCo c (RCoDom r) = RCoDom (shiftRCo c r)
shiftRCo c (RCoSoloField r) = RCoSoloField (shiftRCo c r)
shiftRCo c (RCoCod r) = RCoCod (shiftRCo c r)
shiftRCo c (RCoInst r t) = RCoInst (shiftRCo c r) (shiftTy c t)
shiftRCo c (RCoInstK r t) = RCoInstK (shiftRCo c r) (shiftTy c t)
shiftRCo c (RCoInstArr r t) = RCoInstArr (shiftRCo c r) (shiftTy c t)
shiftRCo c (RCoPiDom r) = RCoPiDom (shiftRCo c r)
shiftRCo c (RCoFunDom r) = RCoFunDom (shiftRCo c r)
shiftRCo c (RCoRCoArrL r) = RCoRCoArrL (shiftRCo c r)
shiftRCo c (RCoRCoArrR r) = RCoRCoArrR (shiftRCo c r)
shiftRCo c (RCoInstR r e) = RCoInstR (shiftRCo c r) (shiftE c e)
shiftRCo c (RCoFunInst r e) = RCoFunInst (shiftRCo c r) (shiftE c e)
shiftRCo c (RCoCoInst r co) = RCoCoInst (shiftRCo c r) (shiftCo c co)
shiftRCo c (RCoRCoInst r co) = RCoRCoInst (shiftRCo c r) (shiftRCo c co)
shiftRCo c (RCoField j k xs kos es r) = RCoField j k (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftRCo c r)
shiftRCo c (RCoSizeArr co r) = RCoSizeArr (shiftCo c co) (shiftRCo c r)
shiftRCo c (RCoSizeArrCod r) = RCoSizeArrCod (shiftRCo c r)

-- | 'shiftRCo' for one argument of 'RCoCon'.
shiftRArg :: Nat -> RArg -> RArg
shiftRArg c (RANom co) = RANom (shiftCo c co)
shiftRArg c (RARep r) = RARep (shiftRCo c r)
shiftRArg c (RAPhant t1 t2) = RAPhant (shiftTy c t1) (shiftTy c t2)
shiftRArg c (RASizeOrd ev) = RASizeOrd (shiftSizeOrd c ev)
shiftRArg c (RASizeSub ev) = RASizeSub (shiftSizeSub c ev)

-- | 'shiftRArg' on each argument of a list.
shiftRArgs :: Nat -> List RArg -> List RArg
shiftRArgs _ [] = []
shiftRArgs c (a : as) = shiftRArg c a : shiftRArgs c as

-- | Select the representational replacement when the variable matches the cutoff.
substRCoVar :: Repl -> Maybe Nat -> RCo
substRCoVar _ (Just y) = RCoVar y
substRCoVar s Nothing = replRCo s

-- | 'substTy' for a representational coercion.
substRCo :: Nat -> Repl -> RCo -> RCo
substRCo c s (RCoVar x) = substRCoVar s (thick c x)
substRCo c s (RCoRefl t) = RCoRefl (substTy c s t)
substRCo c s (RCoSym r) = RCoSym (substRCo c s r)
substRCo c s (RCoTrans r1 r2) = RCoTrans (substRCo c s r1) (substRCo c s r2)
substRCo c s (RCoSub co) = RCoSub (substCo c s co)
substRCo c s (RCoNew d ts) = RCoNew d (substTys c s ts)
substRCo c s (RCoArr tm mf cpi r1 r2) = RCoArr tm (substTy c s mf) (substCo c s cpi) (substRCo c s r1) (substRCo c s r2)
substRCo c s (RCoAll tm mf k r) = RCoAll tm (substTy c s mf) (substKind c s k) (substRCo (Succ c) (shiftRepl Zero s) r)
substRCo c s (RCoAllD tm cm kco r) = RCoAllD tm (substCo c s cm) (substKCo c s kco) (substRCo (Succ c) (shiftRepl Zero s) r)
substRCo c s (RCoReplay a b orig cur) = RCoReplay (substTy c s a) (substTy c s b) (substE c s orig) (substE c s cur)
substRCo c s (RCoPackPush l r p co) = RCoPackPush (substTy c s l) (substTy c s r) (substE c s p) (substRCo c s co)
substRCo c s (RCoExists flag r) = RCoExists flag (substRCo c s r)
substRCo c s (RCoPi tm vl vr pi a r) = RCoPi tm vl vr (substTy c s pi) (substTy c s a) (substRCo (Succ c) (shiftRepl Zero s) r)
substRCo c s (RCoPiD tm vl vr cpi c1 r2) = RCoPiD tm vl vr (substCo c s cpi) (substCo c s c1) (substRCo (Succ c) (shiftRepl Zero s) r2)
substRCo c s (RCoCon d rargs) = RCoCon d (substRArgs c s rargs)
substRCo c s (RCoApp r co) = RCoApp (substRCo c s r) (substCo c s co)
substRCo c s (RCoDom r) = RCoDom (substRCo c s r)
substRCo c s (RCoSoloField r) = RCoSoloField (substRCo c s r)
substRCo c s (RCoCod r) = RCoCod (substRCo c s r)
substRCo c s (RCoInst r t) = RCoInst (substRCo c s r) (substTy c s t)
substRCo c s (RCoInstK r t) = RCoInstK (substRCo c s r) (substTy c s t)
substRCo c s (RCoInstArr r t) = RCoInstArr (substRCo c s r) (substTy c s t)
substRCo c s (RCoPiDom r) = RCoPiDom (substRCo c s r)
substRCo c s (RCoFunDom r) = RCoFunDom (substRCo c s r)
substRCo c s (RCoRCoArrL r) = RCoRCoArrL (substRCo c s r)
substRCo c s (RCoRCoArrR r) = RCoRCoArrR (substRCo c s r)
substRCo c s (RCoInstR r e) = RCoInstR (substRCo c s r) (substE c s e)
substRCo c s (RCoFunInst r e) = RCoFunInst (substRCo c s r) (substE c s e)
substRCo c s (RCoCoInst r co) = RCoCoInst (substRCo c s r) (substCo c s co)
substRCo c s (RCoRCoInst r co) = RCoRCoInst (substRCo c s r) (substRCo c s co)
substRCo c s (RCoField j k xs kos es r) = RCoField j k (substTys c s xs) (substRArgs c s kos) (substEs c s es) (substRCo c s r)
substRCo c s (RCoSizeArr co r) = RCoSizeArr (substCo c s co) (substRCo c s r)
substRCo c s (RCoSizeArrCod r) = RCoSizeArrCod (substRCo c s r)

-- | 'substRCo' for one argument of 'RCoCon'.
substRArg :: Nat -> Repl -> RArg -> RArg
substRArg c s (RANom co) = RANom (substCo c s co)
substRArg c s (RARep r) = RARep (substRCo c s r)
substRArg c s (RAPhant t1 t2) = RAPhant (substTy c s t1) (substTy c s t2)
substRArg c s (RASizeOrd ev) = RASizeOrd (substSizeOrd c s ev)
substRArg c s (RASizeSub ev) = RASizeSub (substSizeSub c s ev)

-- | 'substRArg' on each argument of a list.
substRArgs :: Nat -> Repl -> List RArg -> List RArg
substRArgs _ _ [] = []
substRArgs c s (a : as) = substRArg c s a : substRArgs c s as

-- | Make a gap for a new variable at position @c@ in a 'SubMultCo'.
shiftSubMultCo :: Nat -> SubMultCo -> SubMultCo
shiftSubMultCo c (SMCoRefl t) = SMCoRefl (shiftTy c t)
shiftSubMultCo c (SMCoOne tm mf w a b) = SMCoOne tm (shiftTy c mf) (shiftTy c w) (shiftTy c a) (shiftTy c b)
shiftSubMultCo c (SMCoArr tm mf pi sc1 sc2) = SMCoArr tm (shiftTy c mf) (shiftTy c pi) (shiftSubMultCo c sc1) (shiftSubMultCo c sc2)
shiftSubMultCo c (SMCoAll tm mf k sc) = SMCoAll tm (shiftTy c mf) (shiftKind c k) (shiftSubMultCo (Succ c) sc)
shiftSubMultCo c (SMCoPi tm vis pi a sc) = SMCoPi tm vis (shiftTy c pi) (shiftTy c a) (shiftSubMultCo (Succ c) sc)
shiftSubMultCo c (SMCoTrans c1 c2) = SMCoTrans (shiftSubMultCo c c1) (shiftSubMultCo c c2)

-- | 'substTy' for a 'SubMultCo'.
substSubMultCo :: Nat -> Repl -> SubMultCo -> SubMultCo
substSubMultCo c s (SMCoRefl t) = SMCoRefl (substTy c s t)
substSubMultCo c s (SMCoOne tm mf w a b) = SMCoOne tm (substTy c s mf) (substTy c s w) (substTy c s a) (substTy c s b)
substSubMultCo c s (SMCoArr tm mf pi sc1 sc2) = SMCoArr tm (substTy c s mf) (substTy c s pi) (substSubMultCo c s sc1) (substSubMultCo c s sc2)
substSubMultCo c s (SMCoAll tm mf k sc) = SMCoAll tm (substTy c s mf) (substKind c s k) (substSubMultCo (Succ c) (shiftRepl Zero s) sc)
substSubMultCo c s (SMCoPi tm vis pi a sc) = SMCoPi tm vis (substTy c s pi) (substTy c s a) (substSubMultCo (Succ c) (shiftRepl Zero s) sc)
substSubMultCo c s (SMCoTrans c1 c2) = SMCoTrans (substSubMultCo c s c1) (substSubMultCo c s c2)

-- | Make a gap for a new variable at position @c@ in a 'SizeOrdEv'.
shiftSizeOrd :: Nat -> SizeOrdEv -> SizeOrdEv
shiftSizeOrd c (SOrdVar x) = SOrdVar (shiftVar c x)
shiftSizeOrd c (SOrdCast ev c1 c2) = SOrdCast (shiftSizeOrd c ev) (shiftCo c c1) (shiftCo c c2)
shiftSizeOrd c (SOrdReflLe s i) = SOrdReflLe s (shiftTy c i)
shiftSizeOrd c (SOrdZeroLe i) = SOrdZeroLe (shiftTy c i)
shiftSizeOrd c (SOrdUpLt i) = SOrdUpLt (shiftTy c i)
shiftSizeOrd c (SOrdTransLe s e1 e2) = SOrdTransLe s (shiftSizeOrd c e1) (shiftSizeOrd c e2)
shiftSizeOrd c (SOrdTransLt s e1 e2) = SOrdTransLt s (shiftSizeOrd c e1) (shiftSizeOrd c e2)
shiftSizeOrd c (SOrdTransLtLe s e1 e2) = SOrdTransLtLe s (shiftSizeOrd c e1) (shiftSizeOrd c e2)
shiftSizeOrd c (SOrdTransLeLt s e1 e2) = SOrdTransLeLt s (shiftSizeOrd c e1) (shiftSizeOrd c e2)
shiftSizeOrd c (SOrdLtToLe e) = SOrdLtToLe (shiftSizeOrd c e)
shiftSizeOrd c (SOrdUpMonoLe e) = SOrdUpMonoLe (shiftSizeOrd c e)
shiftSizeOrd c (SOrdUpMonoLt e) = SOrdUpMonoLt (shiftSizeOrd c e)
shiftSizeOrd c (SOrdLtUp e) = SOrdLtUp (shiftSizeOrd c e)
shiftSizeOrd c (SOrdUpLe e) = SOrdUpLe (shiftSizeOrd c e)
shiftSizeOrd c (SOrdMaxL i j) = SOrdMaxL (shiftTy c i) (shiftTy c j)
shiftSizeOrd c (SOrdMaxR i j) = SOrdMaxR (shiftTy c i) (shiftTy c j)
shiftSizeOrd c (SOrdMaxLubLe e1 e2) = SOrdMaxLubLe (shiftSizeOrd c e1) (shiftSizeOrd c e2)
shiftSizeOrd c (SOrdMaxLubLt s e1 e2) = SOrdMaxLubLt s (shiftSizeOrd c e1) (shiftSizeOrd c e2)
shiftSizeOrd c (SOrdFinInf i) = SOrdFinInf (shiftTy c i)
shiftSizeOrd c (SOrdLeInf s) = SOrdLeInf (shiftTy c s)
shiftSizeOrd c (SOrdExtZeroLe s) = SOrdExtZeroLe (shiftTy c s)
shiftSizeOrd c (SOrdFinMonoLe e) = SOrdFinMonoLe (shiftSizeOrd c e)
shiftSizeOrd c (SOrdFinUnpackLe e) = SOrdFinUnpackLe (shiftSizeOrd c e)
shiftSizeOrd c (SOrdFinLt e) = SOrdFinLt (shiftSizeOrd c e)
shiftSizeOrd c (SOrdFinUnpackLt e) = SOrdFinUnpackLt (shiftSizeOrd c e)
shiftSizeOrd c (SOrdExtLtToLe e) = SOrdExtLtToLe (shiftSizeOrd c e)
shiftSizeOrd c (SOrdExtUpLe e) = SOrdExtUpLe (shiftSizeOrd c e)
shiftSizeOrd c (SOrdExtLtToUpLe e) = SOrdExtLtToUpLe (shiftSizeOrd c e)
shiftSizeOrd c (SOrdExtMaxLubLe e1 e2) = SOrdExtMaxLubLe (shiftSizeOrd c e1) (shiftSizeOrd c e2)

-- | Select the size ordering replacement when the variable matches the cutoff.
substSizeOrdVar :: Repl -> Maybe Nat -> SizeOrdEv
substSizeOrdVar _ (Just y) = SOrdVar y
substSizeOrdVar s Nothing = replSizeOrd s

-- | 'substTy' for a 'SizeOrdEv'.
substSizeOrd :: Nat -> Repl -> SizeOrdEv -> SizeOrdEv
substSizeOrd c s (SOrdVar x) = substSizeOrdVar s (thick c x)
substSizeOrd c s (SOrdCast ev c1 c2) = SOrdCast (substSizeOrd c s ev) (substCo c s c1) (substCo c s c2)
substSizeOrd c s (SOrdReflLe sz i) = SOrdReflLe sz (substTy c s i)
substSizeOrd c s (SOrdZeroLe i) = SOrdZeroLe (substTy c s i)
substSizeOrd c s (SOrdUpLt i) = SOrdUpLt (substTy c s i)
substSizeOrd c s (SOrdTransLe sz e1 e2) = SOrdTransLe sz (substSizeOrd c s e1) (substSizeOrd c s e2)
substSizeOrd c s (SOrdTransLt sz e1 e2) = SOrdTransLt sz (substSizeOrd c s e1) (substSizeOrd c s e2)
substSizeOrd c s (SOrdTransLtLe sz e1 e2) = SOrdTransLtLe sz (substSizeOrd c s e1) (substSizeOrd c s e2)
substSizeOrd c s (SOrdTransLeLt sz e1 e2) = SOrdTransLeLt sz (substSizeOrd c s e1) (substSizeOrd c s e2)
substSizeOrd c s (SOrdLtToLe e) = SOrdLtToLe (substSizeOrd c s e)
substSizeOrd c s (SOrdUpMonoLe e) = SOrdUpMonoLe (substSizeOrd c s e)
substSizeOrd c s (SOrdUpMonoLt e) = SOrdUpMonoLt (substSizeOrd c s e)
substSizeOrd c s (SOrdLtUp e) = SOrdLtUp (substSizeOrd c s e)
substSizeOrd c s (SOrdUpLe e) = SOrdUpLe (substSizeOrd c s e)
substSizeOrd c s (SOrdMaxL i j) = SOrdMaxL (substTy c s i) (substTy c s j)
substSizeOrd c s (SOrdMaxR i j) = SOrdMaxR (substTy c s i) (substTy c s j)
substSizeOrd c s (SOrdMaxLubLe e1 e2) = SOrdMaxLubLe (substSizeOrd c s e1) (substSizeOrd c s e2)
substSizeOrd c s (SOrdMaxLubLt sz e1 e2) = SOrdMaxLubLt sz (substSizeOrd c s e1) (substSizeOrd c s e2)
substSizeOrd c s (SOrdFinInf i) = SOrdFinInf (substTy c s i)
substSizeOrd c s (SOrdLeInf i) = SOrdLeInf (substTy c s i)
substSizeOrd c s (SOrdExtZeroLe i) = SOrdExtZeroLe (substTy c s i)
substSizeOrd c s (SOrdFinMonoLe e) = SOrdFinMonoLe (substSizeOrd c s e)
substSizeOrd c s (SOrdFinUnpackLe e) = SOrdFinUnpackLe (substSizeOrd c s e)
substSizeOrd c s (SOrdFinLt e) = SOrdFinLt (substSizeOrd c s e)
substSizeOrd c s (SOrdFinUnpackLt e) = SOrdFinUnpackLt (substSizeOrd c s e)
substSizeOrd c s (SOrdExtLtToLe e) = SOrdExtLtToLe (substSizeOrd c s e)
substSizeOrd c s (SOrdExtUpLe e) = SOrdExtUpLe (substSizeOrd c s e)
substSizeOrd c s (SOrdExtLtToUpLe e) = SOrdExtLtToUpLe (substSizeOrd c s e)
substSizeOrd c s (SOrdExtMaxLubLe e1 e2) = SOrdExtMaxLubLe (substSizeOrd c s e1) (substSizeOrd c s e2)

-- | Make a gap for a new variable at position @c@ in a 'SizeSubEv'.
shiftSizeSub :: Nat -> SizeSubEv -> SizeSubEv
shiftSizeSub c (SSubVar x) = SSubVar (shiftVar c x)
shiftSizeSub c (SubCast ev co) = SubCast (shiftSizeSub c ev) (shiftCo c co)
shiftSizeSub c (SubRefl t) = SubRefl (shiftTy c t)
shiftSizeSub c (SubTrans s1 s2) = SubTrans (shiftSizeSub c s1) (shiftSizeSub c s2)
shiftSizeSub c (SubFun tm mf mp sd sc) = SubFun tm (shiftTy c mf) (shiftTy c mp) (shiftSizeSub c sd) (shiftSizeSub c sc)
shiftSizeSub c (SubDelay sz i j f g le pw) =
    SubDelay sz (shiftTy c i) (shiftTy c j) (shiftTy c f) (shiftTy c g) (shiftSizeOrd c le) (shiftSizeSub (Succ (Succ c)) pw)

-- | Select the size subtyping replacement when the variable matches the cutoff.
substSizeSubVar :: Repl -> Maybe Nat -> SizeSubEv
substSizeSubVar _ (Just y) = SSubVar y
substSizeSubVar s Nothing = replSizeSub s

-- | 'substTy' for a 'SizeSubEv'.
substSizeSub :: Nat -> Repl -> SizeSubEv -> SizeSubEv
substSizeSub c s (SSubVar x) = substSizeSubVar s (thick c x)
substSizeSub c s (SubCast ev co) = SubCast (substSizeSub c s ev) (substCo c s co)
substSizeSub c s (SubRefl t) = SubRefl (substTy c s t)
substSizeSub c s (SubTrans s1 s2) = SubTrans (substSizeSub c s s1) (substSizeSub c s s2)
substSizeSub c s (SubFun tm mf mp sd sc) = SubFun tm (substTy c s mf) (substTy c s mp) (substSizeSub c s sd) (substSizeSub c s sc)
substSizeSub c s (SubDelay sz i j f g le pw) =
    SubDelay
        sz
        (substTy c s i)
        (substTy c s j)
        (substTy c s f)
        (substTy c s g)
        (substSizeOrd c s le)
        (substSizeSub (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) pw)

-- | Make a gap for a new variable at position @c@ in an expression.
shiftE :: Nat -> Expr -> Expr
shiftE _ (EMatch m) = EMatch m
shiftE _ EMultOne = EMultOne
shiftE _ EMultMany = EMultMany
shiftE c (EMultMul p q) = EMultMul (shiftE c p) (shiftE c q)
shiftE _ ESize0 = ESize0
shiftE c (ESizeUp i) = ESizeUp (shiftE c i)
shiftE c (ESizeMax i j) = ESizeMax (shiftE c i) (shiftE c j)
shiftE c (ESizeFin i) = ESizeFin (shiftE c i)
shiftE _ ESizeInfty = ESizeInfty
shiftE c (EVar x) = EVar (shiftVar c x)
shiftE c (ELam tm pi a b) = ELam tm (shiftTy c pi) (shiftTy c a) (shiftE (Succ c) b)
shiftE c (ELamR tm vis pi a b) = ELamR tm vis (shiftTy c pi) (shiftTy c a) (shiftE (Succ c) b)
shiftE c (EIntAdd w a b) = EIntAdd w (shiftE c a) (shiftE c b)
shiftE c (EApp f e) = EApp (shiftE c f) (shiftE c e)
shiftE c (ETLam tm k b) = ETLam tm (shiftKind c k) (shiftE (Succ c) b)
shiftE c (ETApp e t) = ETApp (shiftE c e) (shiftTy c t)
shiftE c (ECoLam t1 t2 b) = ECoLam (shiftTy c t1) (shiftTy c t2) (shiftE (Succ c) b)
shiftE c (ECoLamR t1 t2 b) = ECoLamR (shiftTy c t1) (shiftTy c t2) (shiftE (Succ c) b)
shiftE c (EPack ty w e) = EPack (shiftTy c ty) (shiftTy c w) (shiftE c e)
shiftE c (EUnpack q t p r body) = EUnpack (shiftTy c q) (shiftTy c t) (shiftE c p) (shiftTy c r) (shiftE (Succ (Succ c)) body)
shiftE c (EObservedField t p q) = EObservedField (shiftTy c t) (shiftE c p) (shiftE c q)
shiftE c (EPrivateField t p q) = EPrivateField (shiftTy c t) (shiftE c p) (shiftE c q)
shiftE c (EObservedCase t p e r arms) = EObservedCase (shiftTy c t) (shiftE c p) (shiftE c e) (shiftTy c r) (shiftEs (Succ (Succ c)) arms)
shiftE c (EUnpackNested t e r arms) = EUnpackNested (shiftTy c t) (shiftE c e) (shiftTy c r) (shiftEs (Succ (Succ c)) arms)
shiftE c (EUnpackCase t e r arms) = EUnpackCase (shiftTy c t) (shiftE c e) (shiftTy c r) (shiftEs (Succ c) arms)
shiftE c (EUnpackPack q ty w e body) =
    EUnpackPack (shiftTy c q) (shiftTy c ty) (shiftTy c w) (shiftE c e) (shiftE (Succ (Succ c)) body)
shiftE c (ECoApp e k) = ECoApp (shiftE c e) (shiftCo c k)
shiftE c (ECoAppR e k) = ECoAppR (shiftE c e) (shiftRCo c k)
shiftE c (ECast e k) = ECast (shiftE c e) (shiftCo c k)
shiftE c (ECastR e r) = ECastR (shiftE c e) (shiftRCo c r)
shiftE c (ESubMult e sc) = ESubMult (shiftE c e) (shiftSubMultCo c sc)
shiftE c (ESizeOrdLam p b) = ESizeOrdLam (shiftTy c p) (shiftE (Succ c) b)
shiftE c (ESizeSubLam a b body) = ESizeSubLam (shiftTy c a) (shiftTy c b) (shiftE (Succ c) body)
shiftE c (ESizeOrdApp f ev) = ESizeOrdApp (shiftE c f) (shiftSizeOrd c ev)
shiftE c (ESizeSubApp f ev) = ESizeSubApp (shiftE c f) (shiftSizeSub c ev)
shiftE c (EDelay s i f g) = EDelay s (shiftTy c i) (shiftTy c f) (shiftE c g)
shiftE c (EForce j ev d) = EForce (shiftTy c j) (shiftSizeOrd c ev) (shiftE c d)
shiftE c (ECoerceSize e sub) = ECoerceSize (shiftE c e) (shiftSizeSub c sub)
shiftE c (ECon d i ts ord xs kos es) = ECon d i (shiftTys c ts) ord (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftE c (ECaseMatch e r m u) = ECaseMatch (shiftE c e) (shiftTy c r) (shiftE c m) (shiftE c u)
shiftE c (ECaseLit e r keys alts def) = ECaseLit (shiftE c e) (shiftTy c r) keys (shiftEs (Succ c) alts) (shiftE (Succ c) def)
shiftE c (ECase q e r alts) = ECase (shiftTy c q) (shiftE c e) (shiftTy c r) (shiftEs c alts)
shiftE c (ECaseR q i e co r alts) = ECaseR (shiftTy c q) (shiftTy c i) (shiftE c e) (shiftCo c co) (shiftTy c r) (shiftEs c alts)
shiftE c (ELet pi a e b) = ELet (shiftTy c pi) (shiftTy c a) (shiftE c e) (shiftE (Succ c) b)
shiftE _ (ELit l) = ELit l
shiftE c (ESolo e) = ESolo (shiftE c e)
shiftE c (ECaseSolo e arm) = ECaseSolo (shiftE c e) (shiftE c arm)
shiftE c (EFix a e) = EFix (shiftTy c a) (shiftE (Succ c) e)
shiftE c (ETy t) = ETy (shiftTy c t)
shiftE c (EAbsurd r co) = EAbsurd (shiftTy c r) (shiftCo c co)

-- | 'shiftE' on each expression of a list.
shiftEs :: Nat -> List Expr -> List Expr
shiftEs _ [] = []
shiftEs c (e : es) = shiftE c e : shiftEs c es

-- | The result of a substitution at one term variable occurrence.
substEVar :: Repl -> Maybe Nat -> Expr
substEVar _ (Just y) = EVar y
substEVar s Nothing = replE s

-- | 'substTy' for an expression.
substE :: Nat -> Repl -> Expr -> Expr
substE _ _ (EMatch m) = EMatch m
substE _ _ EMultOne = EMultOne
substE _ _ EMultMany = EMultMany
substE c s (EMultMul p q) = EMultMul (substE c s p) (substE c s q)
substE _ _ ESize0 = ESize0
substE c s (ESizeUp i) = ESizeUp (substE c s i)
substE c s (ESizeMax i j) = ESizeMax (substE c s i) (substE c s j)
substE c s (ESizeFin i) = ESizeFin (substE c s i)
substE _ _ ESizeInfty = ESizeInfty
substE c s (EVar x) = substEVar s (thick c x)
substE c s (ELam tm pi a b) =
    ELam tm (substTy c s pi) (substTy c s a) (substE (Succ c) (shiftRepl Zero s) b)
substE c s (ELamR tm vis pi a b) =
    ELamR tm vis (substTy c s pi) (substTy c s a) (substE (Succ c) (shiftRepl Zero s) b)
substE c s (EIntAdd w a b) = EIntAdd w (substE c s a) (substE c s b)
substE c s (EApp f e) = EApp (substE c s f) (substE c s e)
substE c s (ETLam tm k b) =
    ETLam tm (substKind c s k) (substE (Succ c) (shiftRepl Zero s) b)
substE c s (ETApp e t) = ETApp (substE c s e) (substTy c s t)
substE c s (ECoLam t1 t2 b) =
    ECoLam
        (substTy c s t1)
        (substTy c s t2)
        (substE (Succ c) (shiftRepl Zero s) b)
substE c s (ECoLamR t1 t2 b) =
    ECoLamR
        (substTy c s t1)
        (substTy c s t2)
        (substE (Succ c) (shiftRepl Zero s) b)
substE c s (EPack ty w e) = EPack (substTy c s ty) (substTy c s w) (substE c s e)
substE c s (EUnpack q t p r body) = EUnpack (substTy c s q) (substTy c s t) (substE c s p) (substTy c s r) (substE (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) body)
substE c s (EObservedField t p q) = EObservedField (substTy c s t) (substE c s p) (substE c s q)
substE c s (EPrivateField t p q) = EPrivateField (substTy c s t) (substE c s p) (substE c s q)
substE c s (EObservedCase t p e r arms) = EObservedCase (substTy c s t) (substE c s p) (substE c s e) (substTy c s r) (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) arms)
substE c s (EUnpackNested t e r arms) = EUnpackNested (substTy c s t) (substE c s e) (substTy c s r) (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) arms)
substE c s (EUnpackCase t e r arms) = EUnpackCase (substTy c s t) (substE c s e) (substTy c s r) (substEs (Succ c) (shiftRepl Zero s) arms)
substE c s (EUnpackPack q ty w e body) =
    EUnpackPack (substTy c s q) (substTy c s ty) (substTy c s w) (substE c s e) (substE (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) body)
substE c s (ECoApp e k) = ECoApp (substE c s e) (substCo c s k)
substE c s (ECoAppR e k) = ECoAppR (substE c s e) (substRCo c s k)
substE c s (ECast e k) = ECast (substE c s e) (substCo c s k)
substE c s (ECastR e r) = ECastR (substE c s e) (substRCo c s r)
substE c s (ESubMult e sc) = ESubMult (substE c s e) (substSubMultCo c s sc)
substE c s (ESizeOrdLam p b) = ESizeOrdLam (substTy c s p) (substE (Succ c) (shiftRepl Zero s) b)
substE c s (ESizeSubLam a b body) = ESizeSubLam (substTy c s a) (substTy c s b) (substE (Succ c) (shiftRepl Zero s) body)
substE c s (ESizeOrdApp f ev) = ESizeOrdApp (substE c s f) (substSizeOrd c s ev)
substE c s (ESizeSubApp f ev) = ESizeSubApp (substE c s f) (substSizeSub c s ev)
substE c s (EDelay sz i f g) = EDelay sz (substTy c s i) (substTy c s f) (substE c s g)
substE c s (EForce j ev d) = EForce (substTy c s j) (substSizeOrd c s ev) (substE c s d)
substE c s (ECoerceSize e sub) = ECoerceSize (substE c s e) (substSizeSub c s sub)
substE c s (ECon d i ts ord xs kos es) = ECon d i (substTys c s ts) ord (substTys c s xs) (substRArgs c s kos) (substEs c s es)
substE c s (ECaseMatch e r m u) = ECaseMatch (substE c s e) (substTy c s r) (substE c s m) (substE c s u)
substE c s (ECaseLit e r keys alts def) = ECaseLit (substE c s e) (substTy c s r) keys (substEs (Succ c) (shiftRepl Zero s) alts) (substE (Succ c) (shiftRepl Zero s) def)
substE c s (ECase q e r alts) =
    ECase (substTy c s q) (substE c s e) (substTy c s r) (substEs c s alts)
substE c s (ECaseR q i e co r alts) =
    ECaseR
        (substTy c s q)
        (substTy c s i)
        (substE c s e)
        (substCo c s co)
        (substTy c s r)
        (substEs c s alts)
substE c s (ELet pi a e b) =
    ELet
        (substTy c s pi)
        (substTy c s a)
        (substE c s e)
        (substE (Succ c) (shiftRepl Zero s) b)
substE _ _ (ELit l) = ELit l
substE c s (ESolo e) = ESolo (substE c s e)
substE c s (ECaseSolo e arm) = ECaseSolo (substE c s e) (substE c s arm)
substE c s (EFix a e) =
    EFix (substTy c s a) (substE (Succ c) (shiftRepl Zero s) e)
substE c s (ETy t) = ETy (substTy c s t)
substE c s (EAbsurd r co) = EAbsurd (substTy c s r) (substCo c s co)

-- | 'substE' on each expression of a list.
substEs :: Nat -> Repl -> List Expr -> List Expr
substEs _ _ [] = []
substEs c s (e : es) = substE c s e : substEs c s es

{- | The type form of an expression: a variable becomes a type variable
(@TermVarTy@), and a vanilla constructor without type arguments becomes a
promoted constructor of the forms of its fields. Every other expression is
'TTm'.
See Note [Expressions in types].
-}
reflect :: Expr -> Ty
reflect (EMatch m) = TTm (EMatch m)
reflect EMultOne = TMultOne
reflect EMultMany = TMultMany
reflect (EMultMul p q) = TMultMul (reflect p) (reflect q)
reflect ESize0 = TSize0
reflect (ESizeUp i) = TSizeUp (reflect i)
reflect (ESizeMax i j) = TSizeMax (reflect i) (reflect j)
reflect (ESizeFin i) = TSizeFin (reflect i)
reflect ESizeInfty = TSizeInfty
reflect (EVar x) = TVar x
reflect (ECon d i ts ord xs kos es) = reflectCon d i ts ord xs kos es
reflect (ELam tm pi a b) = TTm (ELam tm pi a b)
reflect (ELamR tm vis pi a b) = TTm (ELamR tm vis pi a b)
reflect (EIntAdd w a b) = TTm (EIntAdd w a b)
reflect (EApp f e) = TTm (EApp f e)
reflect (ETLam tm k b) = TTm (ETLam tm k b)
reflect (ETApp e t) = TTm (ETApp e t)
reflect (ECoLam t1 t2 b) = TTm (ECoLam t1 t2 b)
reflect (ECoLamR t1 t2 b) = TTm (ECoLamR t1 t2 b)
reflect (EPack ty w e) = TTm (EPack ty w e)
reflect (EUnpack q t p r body) = TTm (EUnpack q t p r body)
reflect (EObservedField t p q) = TTm (EObservedField t p q)
reflect (EPrivateField t p q) = TTm (EPrivateField t p q)
reflect (EObservedCase t p e r arms) = TTm (EObservedCase t p e r arms)
reflect (EUnpackNested t e r arms) = TTm (EUnpackNested t e r arms)
reflect (EUnpackCase t e r arms) = TTm (EUnpackCase t e r arms)
reflect (EUnpackPack q ty w e body) = TTm (EUnpackPack q ty w e body)
reflect (ECoApp e co) = TTm (ECoApp e co)
reflect (ECoAppR e co) = TTm (ECoAppR e co)
reflect (ECast e co) = TTm (ECast e co)
reflect (ECastR e rco) = TTm (ECastR e rco)
reflect (ESubMult e sc) = TTm (ESubMult e sc)
reflect (ESizeOrdLam p b) = TTm (ESizeOrdLam p b)
reflect (ESizeSubLam a b body) = TTm (ESizeSubLam a b body)
reflect (ESizeOrdApp f ev) = TTm (ESizeOrdApp f ev)
reflect (ESizeSubApp f ev) = TTm (ESizeSubApp f ev)
reflect (EDelay s i f g) = TTm (EDelay s i f g)
reflect (EForce j ev d) = TTm (EForce j ev d)
reflect (ECoerceSize e sub) = TTm (ECoerceSize e sub)
reflect (ECaseMatch e r m u) = TTm (ECaseMatch e r m u)
reflect (ECaseLit e r keys alts def) = TTm (ECaseLit e r keys alts def)
reflect (ECase q e r alts) = TTm (ECase q e r alts)
reflect (ECaseR q i e co r alts) = TTm (ECaseR q i e co r alts)
reflect (ELet pi a e b) = TTm (ELet pi a e b)
reflect (EFix a e) = TTm (EFix a e)
reflect (ELit l) = TTm (ELit l)
reflect (ESolo e) = TTm (ESolo e)
reflect (ECaseSolo e arm) = TTm (ECaseSolo e arm)
reflect (ETy t) = t
reflect (EAbsurd r co) = TTm (EAbsurd r co)

-- | Whether every slot tag is 'TagTm' and matches the length of @es@.
allTagTmLen :: List SlotTag -> List Expr -> Bool
allTagTmLen [] [] = True
allTagTmLen (TagTm : ord) (_ : es) = allTagTmLen ord es
allTagTmLen [] (_ : _) = False
allTagTmLen (TagTm : _) [] = False
allTagTmLen (TagTy : _) _ = False
allTagTmLen (TagTyK : _) _ = False
allTagTmLen (TagTyArr : _) _ = False
allTagTmLen (TagCo : _) _ = False
allTagTmLen (TagPrim : _) _ = False

-- | Dispatch 'reflectCon' on whether all slots are ordinary fields.
reflectConFlag :: Bool -> Nat -> Nat -> List Ty -> List SlotTag -> List Expr -> Ty
reflectConFlag True d i ts _ es = TPro d i ts (reflects es)
reflectConFlag False d i ts ord es = TTm (ECon d i ts ord [] [] es)

-- | 'reflect' on a constructor.
reflectCon :: Nat -> Nat -> List Ty -> List SlotTag -> List Ty -> List RArg -> List Expr -> Ty
reflectCon d i ts ord [] [] es = reflectConFlag (allTagTmLen ord es) d i ts ord es
reflectCon d i ts ord (x : xs) kos es = TTm (ECon d i ts ord (x : xs) kos es)
reflectCon d i ts ord [] (k : kos) es = TTm (ECon d i ts ord [] (k : kos) es)

-- | 'reflect' on each expression of a list.
reflects :: List Expr -> List Ty
reflects [] = []
reflects (e : es) = reflect e : reflects es

{- | The canonical expression of a type: a variable for a variable, a vanilla
constructor for a promoted constructor, and the expression of a 'TTm'. A
type without an expression gives 'ETy'. See Note [Type variables in
expressions].
-}
unreflect :: Ty -> Expr
unreflect TMatchability = ETy TMatchability
unreflect TMultiplicity = ETy TMultiplicity
unreflect TMultOne = EMultOne
unreflect TMultMany = EMultMany
unreflect (TMultMul p q) = EMultMul (unreflect p) (unreflect q)
unreflect TSize = ETy TSize
unreflect TExtSize = ETy TExtSize
unreflect TSize0 = ESize0
unreflect (TSizeUp i) = ESizeUp (unreflect i)
unreflect (TSizeMax i j) = ESizeMax (unreflect i) (unreflect j)
unreflect (TSizeFin i) = ESizeFin (unreflect i)
unreflect TSizeInfty = ESizeInfty
unreflect (TSizeLt s i j) = ETy (TSizeLt s i j)
unreflect (TSizeLe s i j) = ETy (TSizeLe s i j)
unreflect (TSizeSub a b) = ETy (TSizeSub a b)
unreflect (TDelayed s i f) = ETy (TDelayed s i f)
unreflect (TSizeArr p b) = ETy (TSizeArr p b)
unreflect (TVar x) = EVar x
unreflect (TPro d i ts fs) = ECon d i ts (tagsTmTys fs) [] [] (unreflects fs)
unreflect (TTm e) = e
unreflect (TArr tm mf pi a b) = ETy (TArr tm mf pi a b)
unreflect (TAll tm mf k b) = ETy (TAll tm mf k b)
unreflect (TExists flag k b) = ETy (TExists flag k b)
unreflect (TPi tm vis pi a b) = ETy (TPi tm vis pi a b)
unreflect (TCoArr t1 t2 b) = ETy (TCoArr t1 t2 b)
unreflect (TCoArrR t1 t2 b) = ETy (TCoArrR t1 t2 b)
unreflect (THidden p) = ETy (THidden p)
unreflect (TFam f args) = ETy (TFam f args)
unreflect (TCon d) = ETy (TCon d)
unreflect (TPrim p) = ETy (TPrim p)
unreflect (TSolo a) = ETy (TSolo a)
unreflect (TApp f a) = ETy (TApp f a)
unreflect (TCast t rco) = ETy (TCast t rco)
unreflect (TCApp f co) = ETy (TCApp f co)

-- | 'unreflect' on each type of a list.
unreflects :: List Ty -> List Expr
unreflects [] = []
unreflects (t : ts) = unreflect t : unreflects ts

{- | The type at position @x@ of a list. A position out of range gives
'unitBody'; the typing rules use 'nthTy' only on lists of the right length.
-}
nthTy :: List Ty -> Nat -> Ty
nthTy [] _ = TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))
nthTy (t : _) Zero = t
nthTy (_ : ts) (Succ x) = nthTy ts x

{- | An entry of a parameter environment: Pico's argument, a type or a
nominal coercion. See Note [Parameter environment entries].
-}
data Arg
    = -- | A type entry.
      ArgTy Ty
    | -- | A nominal coercion entry.
      ArgCo Co
    deriving (Eq, Show)

-- | The type of an entry. A coercion entry gives 'unitBody' as junk.
argTy :: Arg -> Ty
argTy (ArgTy t) = t
argTy (ArgCo _) = TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))

-- | The coercion of an entry. A type entry gives closed reflexive junk.
argCo :: Arg -> Co
argCo (ArgTy _) = CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
argCo (ArgCo co) = co

{- | The entry at position @x@ of an environment. A position out of range
gives a type entry with 'unitBody' junk, so both projections give the same
junk as for a wrong entry.
-}
argAt :: List Arg -> Nat -> Arg
argAt [] _ = ArgTy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
argAt (a : _) Zero = a
argAt (_ : as) (Succ x) = argAt as x

-- | Length of a parameter environment.
lenArgs :: List Arg -> Nat
lenArgs [] = Zero
lenArgs (_ : as) = Succ (lenArgs as)

-- | The replacement corresponding to one parameter environment entry.
argRepl :: Arg -> Repl
argRepl (ArgTy t) = typeRepl t
argRepl (ArgCo co) = coerRepl co

-- | An environment of type entries.
tyArgs :: List Ty -> List Arg
tyArgs [] = []
tyArgs (t : ts) = ArgTy t : tyArgs ts

-- | 'shiftTy' or 'shiftCo' on an entry.
shiftArg :: Nat -> Arg -> Arg
shiftArg c (ArgTy t) = ArgTy (shiftTy c t)
shiftArg c (ArgCo co) = ArgCo (shiftCo c co)

-- | 'shiftArg' on each entry of a list.
shiftArgs :: Nat -> List Arg -> List Arg
shiftArgs _ [] = []
shiftArgs c (a : as) = shiftArg c a : shiftArgs c as

-- | 'substTy' or 'substCo' on an entry.
substArg :: Nat -> Repl -> Arg -> Arg
substArg c s (ArgTy t) = ArgTy (substTy c s t)
substArg c s (ArgCo co) = ArgCo (substCo c s co)

-- | 'substArg' on each entry of a list.
substArgs :: Nat -> Repl -> List Arg -> List Arg
substArgs _ _ [] = []
substArgs c s (a : as) = substArg c s a : substArgs c s as

-- | Natural number addition.
addNat :: Nat -> Nat -> Nat
addNat Zero n = n
addNat (Succ m) n = Succ (addNat m n)

-- | Boolean strict inequality @x < d@.
ltNat :: Nat -> Nat -> Bool
ltNat _ Zero = False
ltNat Zero (Succ _) = True
ltNat (Succ x) (Succ d) = ltNat x d

-- | Dispatch helper for 'coVarBelow'.
coVarBelowFlag :: Bool -> List Arg -> Nat -> Co
coVarBelowFlag True _ x = CoVar x
coVarBelowFlag False ts x = argCo (argAt ts x)

{- | A coercion variable under @d@ local binders. A variable below @d@ stays
bound. Every other variable reads the coercion of its entry in @ts@. See
Note [Parameter environment entries].
-}
coVarBelow :: Nat -> List Arg -> Nat -> Co
coVarBelow d ts x = coVarBelowFlag (ltNat x d) ts x

-- | Dispatch helper for 'rcoVarBelow'.
rcoVarBelowFlag :: Bool -> List Arg -> Nat -> RCo
rcoVarBelowFlag True _ x = RCoVar x
rcoVarBelowFlag False ts x = RCoSub (argCo (argAt ts x))

{- | A representational coercion variable under @d@ local binders. A
variable below @d@ stays bound. Every other variable reads the nominal
coercion of its entry in @ts@, as a 'RCoSub'.
-}
rcoVarBelow :: Nat -> List Arg -> Nat -> RCo
rcoVarBelow d ts x = rcoVarBelowFlag (ltNat x d) ts x

-- | Dispatch helper for 'sizeOrdVarBelow'.
sizeOrdVarBelowFlag :: Bool -> Nat -> SizeOrdEv
sizeOrdVarBelowFlag True x = SOrdVar x
sizeOrdVarBelowFlag False _ = SOrdReflLe SortSize TSize0

-- | A size ordering variable under @d@ local binders stays bound below @d@.
sizeOrdVarBelow :: Nat -> Nat -> SizeOrdEv
sizeOrdVarBelow d x = sizeOrdVarBelowFlag (ltNat x d) x

-- | Dispatch helper for 'sizeSubVarBelow'.
sizeSubVarBelowFlag :: Bool -> Nat -> SizeSubEv
sizeSubVarBelowFlag True x = SSubVar x
sizeSubVarBelowFlag False _ = SubRefl TSize

-- | A size subtyping variable under @d@ local binders stays bound below @d@.
sizeSubVarBelow :: Nat -> Nat -> SizeSubEv
sizeSubVarBelow d x = sizeSubVarBelowFlag (ltNat x d) x

-- | Shift a replacement @n@ times at cutoff @Zero@.
shiftReplN :: Nat -> Repl -> Repl
shiftReplN Zero s = s
shiftReplN (Succ n) s = shiftRepl Zero (shiftReplN n s)

-- | Shift a type @n@ times at cutoff @Zero@.
shiftTyN :: Nat -> Ty -> Ty
shiftTyN Zero t = t
shiftTyN (Succ n) t = shiftTy Zero (shiftTyN n t)

-- | Shift a list of types @n@ times at cutoff @Zero@.
shiftTysN :: Nat -> List Ty -> List Ty
shiftTysN Zero ts = ts
shiftTysN (Succ n) ts = shiftTys Zero (shiftTysN n ts)

-- | Shift an expression @n@ times at cutoff @Zero@.
shiftEN :: Nat -> Expr -> Expr
shiftEN Zero e = e
shiftEN (Succ n) e = shiftE Zero (shiftEN n e)

-- | Shift a coercion @n@ times at cutoff @Zero@.
shiftCoN :: Nat -> Co -> Co
shiftCoN Zero co = co
shiftCoN (Succ n) co = shiftCo Zero (shiftCoN n co)

-- | Shift a kind coercion @n@ times at cutoff @Zero@.
shiftKCoN :: Nat -> KCo -> KCo
shiftKCoN Zero kco = kco
shiftKCoN (Succ n) kco = shiftKCo Zero (shiftKCoN n kco)

-- | Extend parameter environment @ts@ under @d@ local binders.
idVarsPrefix :: Nat -> List Arg -> List Arg
idVarsPrefix Zero ts = ts
idVarsPrefix (Succ d) ts = ArgTy (TVar Zero) : shiftArgs Zero (idVarsPrefix d ts)

-- | 'substParamsD' on a kind at local binder depth @d@.
substParamsKindD :: Nat -> List Arg -> Kind -> Kind
substParamsKindD _ _ KType = KType
substParamsKindD _ _ (KUnboxed rep) = KUnboxed rep
substParamsKindD d ts (KTy a) = KTy (substParamsD d ts a)
substParamsKindD d ts (KFun m k1 k2) =
    KFun (substParamsD d ts m) (substParamsKindD d ts k1) (substParamsKindD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) k2)
substParamsKindD d ts (KCoFun t1 t2 k) =
    KCoFun (substParamsD d ts t1) (substParamsD d ts t2) (substParamsKindD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) k)

{- | Substitute the arguments of a datatype for its parameters at local
binder depth @d@. Parameter @j@ is @TVar j@ at depth @Zero@. Under a
binder, index 0 is the bound variable, depth increments by one, and the
arguments move up by one. Coercion variables below @d@ stay bound.
-}
substParamsD :: Nat -> List Arg -> Ty -> Ty
substParamsD _ _ TMatchability = TMatchability
substParamsD _ _ TMultiplicity = TMultiplicity
substParamsD _ _ TMultOne = TMultOne
substParamsD _ _ TMultMany = TMultMany
substParamsD d ts (TMultMul p q) = TMultMul (substParamsD d ts p) (substParamsD d ts q)
substParamsD _ _ TSize = TSize
substParamsD _ _ TExtSize = TExtSize
substParamsD _ _ TSize0 = TSize0
substParamsD d ts (TSizeUp i) = TSizeUp (substParamsD d ts i)
substParamsD d ts (TSizeMax i j) = TSizeMax (substParamsD d ts i) (substParamsD d ts j)
substParamsD d ts (TSizeFin i) = TSizeFin (substParamsD d ts i)
substParamsD _ _ TSizeInfty = TSizeInfty
substParamsD d ts (TSizeLt s i j) = TSizeLt s (substParamsD d ts i) (substParamsD d ts j)
substParamsD d ts (TSizeLe s i j) = TSizeLe s (substParamsD d ts i) (substParamsD d ts j)
substParamsD d ts (TSizeSub a b) = TSizeSub (substParamsD d ts a) (substParamsD d ts b)
substParamsD d ts (TDelayed s i f) = TDelayed s (substParamsD d ts i) (substParamsD d ts f)
substParamsD d ts (TSizeArr p b) = TSizeArr (substParamsD d ts p) (substParamsD d ts b)
substParamsD _ ts (TVar x) = argTy (argAt ts x)
substParamsD d ts (TArr tm mf pi a b) = TArr tm (substParamsD d ts mf) (substParamsD d ts pi) (substParamsD d ts a) (substParamsD d ts b)
substParamsD d ts (TAll tm mf k b) = TAll tm (substParamsD d ts mf) (substParamsKindD d ts k) (substParamsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b)
substParamsD d ts (TExists flag k b) = TExists flag (substParamsKindD d ts k) (substParamsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b)
substParamsD d ts (TPi tm vis pi a b) = TPi tm vis (substParamsD d ts pi) (substParamsD d ts a) (substParamsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b)
substParamsD d ts (TCoArr t1 t2 b) =
    TCoArr (substParamsD d ts t1) (substParamsD d ts t2) (substParamsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b)
substParamsD d ts (TCoArrR t1 t2 b) =
    TCoArrR (substParamsD d ts t1) (substParamsD d ts t2) (substParamsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b)
substParamsD d ts (THidden p) = THidden (substParamsED d ts p)
substParamsD d ts (TFam f args) = TFam f (substParamsListD d ts args)
substParamsD _ _ (TCon d0) = TCon d0
substParamsD _ _ (TPrim p) = TPrim p
substParamsD d ts (TSolo a) = TSolo (substParamsD d ts a)
substParamsD d ts (TApp f a) = TApp (substParamsD d ts f) (substParamsD d ts a)
substParamsD d ts (TCast t kco) = TCast (substParamsD d ts t) (substParamsKCoD d ts kco)
substParamsD d ts (TCApp f co) = TCApp (substParamsD d ts f) (substParamsCoD d ts co)
substParamsD d ts (TPro d0 i us fs) = TPro d0 i (substParamsListD d ts us) (substParamsListD d ts fs)
substParamsD d ts (TTm e) = TTm (substParamsED d ts e)

-- | 'substParamsD' on each type of a list.
substParamsListD :: Nat -> List Arg -> List Ty -> List Ty
substParamsListD _ _ [] = []
substParamsListD d ts (u : us) = substParamsD d ts u : substParamsListD d ts us

-- | 'substParamsD' on a nominal coercion.
substParamsCoD :: Nat -> List Arg -> Co -> Co
substParamsCoD d ts (CoVar x) = coVarBelow d ts x
substParamsCoD d ts (CoRefl t) = CoRefl (substParamsD d ts t)
substParamsCoD d ts (CoSym k) = CoSym (substParamsCoD d ts k)
substParamsCoD d ts (CoTrans k1 k2) = CoTrans (substParamsCoD d ts k1) (substParamsCoD d ts k2)
substParamsCoD d ts (CoFamily f i args lhs) = CoFamily f i (substParamsListD d ts args) (substParamsListD d ts lhs)
substParamsCoD d ts (CoFamilyCong f cs) = CoFamilyCong f (substParamsCosD d ts cs)
substParamsCoD d ts (CoCon d0 ks) = CoCon d0 (substParamsCosD d ts ks)
substParamsCoD d ts (CoApp c1 c2) = CoApp (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoCApp c0 c1 c2) = CoCApp (substParamsCoD d ts c0) (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoAppL co) = CoAppL (substParamsCoD d ts co)
substParamsCoD d ts (CoAppR co) = CoAppR (substParamsCoD d ts co)
substParamsCoD d ts (CoPro d0 i us ks) = CoPro d0 i (substParamsListD d ts us) (substParamsCosD d ts ks)
substParamsCoD d ts (CoStep e e') = CoStep (substParamsED d ts e) (substParamsED d ts e')
substParamsCoD d ts (CoNth k co) = CoNth k (substParamsCoD d ts co)
substParamsCoD d ts (CoCaseR q i k1 k2 r s0 ks) = CoCaseR (substParamsD d ts q) (substParamsCoD d ts i) (substParamsCoD d ts k1) (substParamsCoD d ts k2) (substParamsCoD d ts r) (substParamsCoD d ts s0) (substParamsCosD d ts ks)
substParamsCoD d ts (CoCase q r s0 ks) = CoCase (substParamsD d ts q) (substParamsCoD d ts r) (substParamsCoD d ts s0) (substParamsCosD d ts ks)
substParamsCoD d ts (CoCall f ks) = CoCall (substParamsED d ts f) (substParamsCosD d ts ks)
substParamsCoD d ts (CoFunExt i f g p) = CoFunExt i (substParamsD d ts f) (substParamsD d ts g) (substParamsED d ts p)
substParamsCoD d ts (CoFieldR j k xs kos es rco) =
    CoFieldR j k (substParamsListD d ts xs) (substParamsRArgsD d ts kos) (substParamsEsD d ts es) (substParamsRCoD d ts rco)
substParamsCoD d ts (CoCoArrL rco) = CoCoArrL (substParamsRCoD d ts rco)
substParamsCoD d ts (CoCoArrR rco) = CoCoArrR (substParamsRCoD d ts rco)
substParamsCoD d ts (CoKindDom kco) = CoKindDom (substParamsKCoD d ts kco)
substParamsCoD d ts (CoMultMul c1 c2) = CoMultMul (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoSelMult co) = CoSelMult (substParamsCoD d ts co)
substParamsCoD d ts (CoSelMultR rco) = CoSelMultR (substParamsRCoD d ts rco)
substParamsCoD d ts (CoSizeUp co) = CoSizeUp (substParamsCoD d ts co)
substParamsCoD d ts (CoSizeUpDom co) = CoSizeUpDom (substParamsCoD d ts co)
substParamsCoD d ts (CoSizeMax c1 c2) = CoSizeMax (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoSizeFin co) = CoSizeFin (substParamsCoD d ts co)
substParamsCoD d ts (CoSizeFinDom co) = CoSizeFinDom (substParamsCoD d ts co)
substParamsCoD d ts (CoSizeLt s c1 c2) = CoSizeLt s (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoSizeLe s c1 c2) = CoSizeLe s (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoSizeOrdL co) = CoSizeOrdL (substParamsCoD d ts co)
substParamsCoD d ts (CoSizeOrdR co) = CoSizeOrdR (substParamsCoD d ts co)
substParamsCoD d ts (CoSizeSub c1 c2) = CoSizeSub (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoSizeSubL co) = CoSizeSubL (substParamsCoD d ts co)
substParamsCoD d ts (CoSizeSubR co) = CoSizeSubR (substParamsCoD d ts co)
substParamsCoD d ts (CoDelayed s c1 c2) = CoDelayed s (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoDelayedSize rco) = CoDelayedSize (substParamsRCoD d ts rco)
substParamsCoD d ts (CoDelayedFn rco) = CoDelayedFn (substParamsRCoD d ts rco)
substParamsCoD d ts (CoSizeArr c1 c2) = CoSizeArr (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoSizeArrDom rco) = CoSizeArrDom (substParamsRCoD d ts rco)
substParamsCoD d ts (CoSizeArrCod co) = CoSizeArrCod (substParamsCoD d ts co)
substParamsCoD d ts (CoArr tm mf cpi c1 c2) = CoArr tm (substParamsD d ts mf) (substParamsCoD d ts cpi) (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoAll tm mf k co) = CoAll tm (substParamsD d ts mf) (substParamsKindD d ts k) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) co)
substParamsCoD d ts (CoAllD tm cm kco cb) = CoAllD tm (substParamsCoD d ts cm) (substParamsKCoD d ts kco) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) cb)
substParamsCoD d ts (CoExists flag co) = CoExists flag (substParamsCoD d ts co)
substParamsCoD d ts (CoPi tm vl vr pi a co) = CoPi tm vl vr (substParamsD d ts pi) (substParamsD d ts a) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) co)
substParamsCoD d ts (CoPiD tm vl vr cpi c1 c2) = CoPiD tm vl vr (substParamsCoD d ts cpi) (substParamsCoD d ts c1) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) c2)
substParamsCoD d ts (CoCoArr e1 e2 b) = CoCoArr (substParamsCoD d ts e1) (substParamsCoD d ts e2) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b)
substParamsCoD d ts (CoPiDom co) = CoPiDom (substParamsCoD d ts co)
substParamsCoD d ts (CoDom co) = CoDom (substParamsCoD d ts co)
substParamsCoD d ts (CoCod co) = CoCod (substParamsCoD d ts co)
substParamsCoD d ts (CoInst co arg) = CoInst (substParamsCoD d ts co) (substParamsCoD d ts arg)
substParamsCoD d ts (CoInstR co arg) = CoInstR (substParamsCoD d ts co) (substParamsCoD d ts arg)
substParamsCoD d ts (CoCoInst co c1 c2) = CoCoInst (substParamsCoD d ts co) (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsCoD d ts (CoGReflFun t kco) = CoGReflFun (substParamsD d ts t) (substParamsKCoD d ts kco)
substParamsCoD d ts (CoGRefl t co) = CoGRefl (substParamsD d ts t) (substParamsCoD d ts co)
substParamsCoD d ts (CoLam tm pi ca cb) = CoLam tm (substParamsD d ts pi) (substParamsCoD d ts ca) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) cb)
substParamsCoD d ts (CoLamR tm vl vr pi ca cb) = CoLamR tm vl vr (substParamsD d ts pi) (substParamsCoD d ts ca) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) cb)
substParamsCoD d ts (CoTLam tm kco cb) = CoTLam tm (substParamsKCoD d ts kco) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) cb)
substParamsCoD d ts (CoCoLam e1 e2 cb) = CoCoLam (substParamsCoD d ts e1) (substParamsCoD d ts e2) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) cb)
substParamsCoD d ts (CoFix ca cb) = CoFix (substParamsCoD d ts ca) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) cb)
substParamsCoD d ts (CoLet pi ca ce cb) = CoLet (substParamsD d ts pi) (substParamsCoD d ts ca) (substParamsCoD d ts ce) (substParamsCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) cb)
substParamsCoD d ts (CoAbsurd r c1 c2) = CoAbsurd (substParamsCoD d ts r) (substParamsCoD d ts c1) (substParamsCoD d ts c2)

-- | 'substParamsCoD' on each coercion of a list.
substParamsCosD :: Nat -> List Arg -> List Co -> List Co
substParamsCosD _ _ [] = []
substParamsCosD d ts (k : ks) = substParamsCoD d ts k : substParamsCosD d ts ks

-- | 'substParamsD' on a kind coercion.
substParamsKCoD :: Nat -> List Arg -> KCo -> KCo
substParamsKCoD d ts (KCoRefl k) = KCoRefl (substParamsKindD d ts k)
substParamsKCoD d ts (KCoSym kc) = KCoSym (substParamsKCoD d ts kc)
substParamsKCoD d ts (KCoTrans kc1 kc2) = KCoTrans (substParamsKCoD d ts kc1) (substParamsKCoD d ts kc2)
substParamsKCoD d ts (KCoTy co) = KCoTy (substParamsCoD d ts co)
substParamsKCoD d ts (KCoFunK cm kc1 kc2) =
    KCoFunK (substParamsCoD d ts cm) (substParamsKCoD d ts kc1) (substParamsKCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) kc2)
substParamsKCoD d ts (KCoCoFun e1 e2 kc) =
    KCoCoFun (substParamsCoD d ts e1) (substParamsCoD d ts e2) (substParamsKCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) kc)
substParamsKCoD d ts (KCoAllDom rco) = KCoAllDom (substParamsRCoD d ts rco)

-- | 'substParamsD' on a representational coercion.
substParamsRCoD :: Nat -> List Arg -> RCo -> RCo
substParamsRCoD d ts (RCoVar x) = rcoVarBelow d ts x
substParamsRCoD d ts (RCoRefl t) = RCoRefl (substParamsD d ts t)
substParamsRCoD d ts (RCoSym r) = RCoSym (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoTrans r1 r2) = RCoTrans (substParamsRCoD d ts r1) (substParamsRCoD d ts r2)
substParamsRCoD d ts (RCoSub co) = RCoSub (substParamsCoD d ts co)
substParamsRCoD d ts (RCoNew d0 us) = RCoNew d0 (substParamsListD d ts us)
substParamsRCoD d ts (RCoArr tm mf cpi r1 r2) = RCoArr tm (substParamsD d ts mf) (substParamsCoD d ts cpi) (substParamsRCoD d ts r1) (substParamsRCoD d ts r2)
substParamsRCoD d ts (RCoAll tm mf k r) = RCoAll tm (substParamsD d ts mf) (substParamsKindD d ts k) (substParamsRCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) r)
substParamsRCoD d ts (RCoAllD tm cm kco r) = RCoAllD tm (substParamsCoD d ts cm) (substParamsKCoD d ts kco) (substParamsRCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) r)
substParamsRCoD d ts (RCoReplay a b orig cur) = RCoReplay (substParamsD d ts a) (substParamsD d ts b) (substParamsED d ts orig) (substParamsED d ts cur)
substParamsRCoD d ts (RCoPackPush l r p co) = RCoPackPush (substParamsD d ts l) (substParamsD d ts r) (substParamsED d ts p) (substParamsRCoD d ts co)
substParamsRCoD d ts (RCoExists flag r) = RCoExists flag (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoPi tm vl vr pi a r) = RCoPi tm vl vr (substParamsD d ts pi) (substParamsD d ts a) (substParamsRCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) r)
substParamsRCoD d ts (RCoPiD tm vl vr cpi c1 r2) = RCoPiD tm vl vr (substParamsCoD d ts cpi) (substParamsCoD d ts c1) (substParamsRCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) r2)
substParamsRCoD d ts (RCoCon d0 rargs) = RCoCon d0 (substParamsRArgsD d ts rargs)
substParamsRCoD d ts (RCoApp r co) = RCoApp (substParamsRCoD d ts r) (substParamsCoD d ts co)
substParamsRCoD d ts (RCoDom r) = RCoDom (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoSoloField r) = RCoSoloField (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoCod r) = RCoCod (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoInst r t) = RCoInst (substParamsRCoD d ts r) (substParamsD d ts t)
substParamsRCoD d ts (RCoInstK r t) = RCoInstK (substParamsRCoD d ts r) (substParamsD d ts t)
substParamsRCoD d ts (RCoInstArr r t) = RCoInstArr (substParamsRCoD d ts r) (substParamsD d ts t)
substParamsRCoD d ts (RCoPiDom r) = RCoPiDom (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoFunDom r) = RCoFunDom (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoRCoArrL r) = RCoRCoArrL (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoRCoArrR r) = RCoRCoArrR (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoInstR r e) = RCoInstR (substParamsRCoD d ts r) (substParamsED d ts e)
substParamsRCoD d ts (RCoFunInst r e) = RCoFunInst (substParamsRCoD d ts r) (substParamsED d ts e)
substParamsRCoD d ts (RCoCoInst r co) = RCoCoInst (substParamsRCoD d ts r) (substParamsCoD d ts co)
substParamsRCoD d ts (RCoRCoInst r co) = RCoRCoInst (substParamsRCoD d ts r) (substParamsRCoD d ts co)
substParamsRCoD d ts (RCoField j k xs kos es r) =
    RCoField j k (substParamsListD d ts xs) (substParamsRArgsD d ts kos) (substParamsEsD d ts es) (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoSizeArr co r) = RCoSizeArr (substParamsCoD d ts co) (substParamsRCoD d ts r)
substParamsRCoD d ts (RCoSizeArrCod r) = RCoSizeArrCod (substParamsRCoD d ts r)

-- | 'substParamsD' on one argument of 'RCoCon'.
substParamsRArgD :: Nat -> List Arg -> RArg -> RArg
substParamsRArgD d ts (RANom co) = RANom (substParamsCoD d ts co)
substParamsRArgD d ts (RARep r) = RARep (substParamsRCoD d ts r)
substParamsRArgD d ts (RAPhant t1 t2) = RAPhant (substParamsD d ts t1) (substParamsD d ts t2)
substParamsRArgD d ts (RASizeOrd ev) = RASizeOrd (substParamsSizeOrdD d ts ev)
substParamsRArgD d ts (RASizeSub ev) = RASizeSub (substParamsSizeSubD d ts ev)

-- | 'substParamsRArgD' on each argument of a list.
substParamsRArgsD :: Nat -> List Arg -> List RArg -> List RArg
substParamsRArgsD _ _ [] = []
substParamsRArgsD d ts (a : as) = substParamsRArgD d ts a : substParamsRArgsD d ts as

-- | 'substParamsD' on a 'SubMultCo'.
substParamsSubMultCoD :: Nat -> List Arg -> SubMultCo -> SubMultCo
substParamsSubMultCoD d ts (SMCoRefl t) = SMCoRefl (substParamsD d ts t)
substParamsSubMultCoD d ts (SMCoOne tm mf w a b) = SMCoOne tm (substParamsD d ts mf) (substParamsD d ts w) (substParamsD d ts a) (substParamsD d ts b)
substParamsSubMultCoD d ts (SMCoArr tm mf pi sc1 sc2) = SMCoArr tm (substParamsD d ts mf) (substParamsD d ts pi) (substParamsSubMultCoD d ts sc1) (substParamsSubMultCoD d ts sc2)
substParamsSubMultCoD d ts (SMCoAll tm mf k sc) = SMCoAll tm (substParamsD d ts mf) (substParamsKindD d ts k) (substParamsSubMultCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) sc)
substParamsSubMultCoD d ts (SMCoPi tm vis pi a sc) = SMCoPi tm vis (substParamsD d ts pi) (substParamsD d ts a) (substParamsSubMultCoD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) sc)
substParamsSubMultCoD d ts (SMCoTrans c1 c2) = SMCoTrans (substParamsSubMultCoD d ts c1) (substParamsSubMultCoD d ts c2)

-- | 'substParamsD' on a 'SizeOrdEv'.
substParamsSizeOrdD :: Nat -> List Arg -> SizeOrdEv -> SizeOrdEv
substParamsSizeOrdD d _ (SOrdVar x) = sizeOrdVarBelow d x
substParamsSizeOrdD d ts (SOrdCast ev c1 c2) = SOrdCast (substParamsSizeOrdD d ts ev) (substParamsCoD d ts c1) (substParamsCoD d ts c2)
substParamsSizeOrdD d ts (SOrdReflLe s i) = SOrdReflLe s (substParamsD d ts i)
substParamsSizeOrdD d ts (SOrdZeroLe i) = SOrdZeroLe (substParamsD d ts i)
substParamsSizeOrdD d ts (SOrdUpLt i) = SOrdUpLt (substParamsD d ts i)
substParamsSizeOrdD d ts (SOrdTransLe s e1 e2) = SOrdTransLe s (substParamsSizeOrdD d ts e1) (substParamsSizeOrdD d ts e2)
substParamsSizeOrdD d ts (SOrdTransLt s e1 e2) = SOrdTransLt s (substParamsSizeOrdD d ts e1) (substParamsSizeOrdD d ts e2)
substParamsSizeOrdD d ts (SOrdTransLtLe s e1 e2) = SOrdTransLtLe s (substParamsSizeOrdD d ts e1) (substParamsSizeOrdD d ts e2)
substParamsSizeOrdD d ts (SOrdTransLeLt s e1 e2) = SOrdTransLeLt s (substParamsSizeOrdD d ts e1) (substParamsSizeOrdD d ts e2)
substParamsSizeOrdD d ts (SOrdLtToLe e) = SOrdLtToLe (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdUpMonoLe e) = SOrdUpMonoLe (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdUpMonoLt e) = SOrdUpMonoLt (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdLtUp e) = SOrdLtUp (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdUpLe e) = SOrdUpLe (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdMaxL i j) = SOrdMaxL (substParamsD d ts i) (substParamsD d ts j)
substParamsSizeOrdD d ts (SOrdMaxR i j) = SOrdMaxR (substParamsD d ts i) (substParamsD d ts j)
substParamsSizeOrdD d ts (SOrdMaxLubLe e1 e2) = SOrdMaxLubLe (substParamsSizeOrdD d ts e1) (substParamsSizeOrdD d ts e2)
substParamsSizeOrdD d ts (SOrdMaxLubLt s e1 e2) = SOrdMaxLubLt s (substParamsSizeOrdD d ts e1) (substParamsSizeOrdD d ts e2)
substParamsSizeOrdD d ts (SOrdFinInf i) = SOrdFinInf (substParamsD d ts i)
substParamsSizeOrdD d ts (SOrdLeInf i) = SOrdLeInf (substParamsD d ts i)
substParamsSizeOrdD d ts (SOrdExtZeroLe i) = SOrdExtZeroLe (substParamsD d ts i)
substParamsSizeOrdD d ts (SOrdFinMonoLe e) = SOrdFinMonoLe (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdFinUnpackLe e) = SOrdFinUnpackLe (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdFinLt e) = SOrdFinLt (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdFinUnpackLt e) = SOrdFinUnpackLt (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdExtLtToLe e) = SOrdExtLtToLe (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdExtUpLe e) = SOrdExtUpLe (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdExtLtToUpLe e) = SOrdExtLtToUpLe (substParamsSizeOrdD d ts e)
substParamsSizeOrdD d ts (SOrdExtMaxLubLe e1 e2) = SOrdExtMaxLubLe (substParamsSizeOrdD d ts e1) (substParamsSizeOrdD d ts e2)

-- | 'substParamsD' on a 'SizeSubEv'.
substParamsSizeSubD :: Nat -> List Arg -> SizeSubEv -> SizeSubEv
substParamsSizeSubD d _ (SSubVar x) = sizeSubVarBelow d x
substParamsSizeSubD d ts (SubCast ev co) = SubCast (substParamsSizeSubD d ts ev) (substParamsCoD d ts co)
substParamsSizeSubD d ts (SubRefl t) = SubRefl (substParamsD d ts t)
substParamsSizeSubD d ts (SubTrans s1 s2) = SubTrans (substParamsSizeSubD d ts s1) (substParamsSizeSubD d ts s2)
substParamsSizeSubD d ts (SubFun tm mf mp sd sc) =
    SubFun tm (substParamsD d ts mf) (substParamsD d ts mp) (substParamsSizeSubD d ts sd) (substParamsSizeSubD d ts sc)
substParamsSizeSubD d ts (SubDelay sz i j f g le pw) =
    SubDelay
        sz
        (substParamsD d ts i)
        (substParamsD d ts j)
        (substParamsD d ts f)
        (substParamsD d ts g)
        (substParamsSizeOrdD d ts le)
        (substParamsSizeSubD (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) pw)

-- | 'substParamsD' on an expression.
substParamsED :: Nat -> List Arg -> Expr -> Expr
substParamsED _ _ (EMatch m) = EMatch m
substParamsED _ _ EMultOne = EMultOne
substParamsED _ _ EMultMany = EMultMany
substParamsED d ts (EMultMul p q) = EMultMul (substParamsED d ts p) (substParamsED d ts q)
substParamsED _ _ ESize0 = ESize0
substParamsED d ts (ESizeUp i) = ESizeUp (substParamsED d ts i)
substParamsED d ts (ESizeMax i j) = ESizeMax (substParamsED d ts i) (substParamsED d ts j)
substParamsED d ts (ESizeFin i) = ESizeFin (substParamsED d ts i)
substParamsED _ _ ESizeInfty = ESizeInfty
substParamsED _ ts (EVar x) = unreflect (argTy (argAt ts x))
substParamsED d ts (ELam tm pi a e) = ELam tm (substParamsD d ts pi) (substParamsD d ts a) (substParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) e)
substParamsED d ts (ELamR tm vis pi a e) = ELamR tm vis (substParamsD d ts pi) (substParamsD d ts a) (substParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) e)
substParamsED d ts (EIntAdd w a b) = EIntAdd w (substParamsED d ts a) (substParamsED d ts b)
substParamsED d ts (EApp f a) = EApp (substParamsED d ts f) (substParamsED d ts a)
substParamsED d ts (ETLam tm k e) = ETLam tm (substParamsKindD d ts k) (substParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) e)
substParamsED d ts (ETApp e t) = ETApp (substParamsED d ts e) (substParamsD d ts t)
substParamsED d ts (ECoLam t1 t2 e) =
    ECoLam (substParamsD d ts t1) (substParamsD d ts t2) (substParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) e)
substParamsED d ts (ECoLamR t1 t2 e) =
    ECoLamR (substParamsD d ts t1) (substParamsD d ts t2) (substParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) e)
substParamsED d ts (EPack ty w e) = EPack (substParamsD d ts ty) (substParamsD d ts w) (substParamsED d ts e)
substParamsED d ts (EUnpack q t p r body) = EUnpack (substParamsD d ts q) (substParamsD d ts t) (substParamsED d ts p) (substParamsD d ts r) (substParamsED (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) body)
substParamsED d ts (EObservedField t p q) = EObservedField (substParamsD d ts t) (substParamsED d ts p) (substParamsED d ts q)
substParamsED d ts (EPrivateField t p q) = EPrivateField (substParamsD d ts t) (substParamsED d ts p) (substParamsED d ts q)
substParamsED d ts (EObservedCase t p e r arms) =
    EObservedCase
        (substParamsD d ts t)
        (substParamsED d ts p)
        (substParamsED d ts e)
        (substParamsD d ts r)
        (substParamsEsD (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) arms)
substParamsED d ts (EUnpackNested t e r arms) =
    EUnpackNested
        (substParamsD d ts t)
        (substParamsED d ts e)
        (substParamsD d ts r)
        (substParamsEsD (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) arms)
substParamsED d ts (EUnpackCase t e r arms) = EUnpackCase (substParamsD d ts t) (substParamsED d ts e) (substParamsD d ts r) (substParamsEsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) arms)
substParamsED d ts (EUnpackPack q ty w e body) =
    EUnpackPack
        (substParamsD d ts q)
        (substParamsD d ts ty)
        (substParamsD d ts w)
        (substParamsED d ts e)
        (substParamsED (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero (ArgTy (TVar Zero) : shiftArgs Zero ts)) body)
substParamsED d ts (ECoApp f k) = ECoApp (substParamsED d ts f) (substParamsCoD d ts k)
substParamsED d ts (ECoAppR f k) = ECoAppR (substParamsED d ts f) (substParamsRCoD d ts k)
substParamsED d ts (ECast e k) = ECast (substParamsED d ts e) (substParamsCoD d ts k)
substParamsED d ts (ECastR e r) = ECastR (substParamsED d ts e) (substParamsRCoD d ts r)
substParamsED d ts (ESubMult e sc) = ESubMult (substParamsED d ts e) (substParamsSubMultCoD d ts sc)
substParamsED d ts (ESizeOrdLam p b) = ESizeOrdLam (substParamsD d ts p) (substParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b)
substParamsED d ts (ESizeSubLam a b body) = ESizeSubLam (substParamsD d ts a) (substParamsD d ts b) (substParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) body)
substParamsED d ts (ESizeOrdApp f ev) = ESizeOrdApp (substParamsED d ts f) (substParamsSizeOrdD d ts ev)
substParamsED d ts (ESizeSubApp f ev) = ESizeSubApp (substParamsED d ts f) (substParamsSizeSubD d ts ev)
substParamsED d ts (EDelay s i f g) = EDelay s (substParamsD d ts i) (substParamsD d ts f) (substParamsED d ts g)
substParamsED d ts (EForce j ev d0) = EForce (substParamsD d ts j) (substParamsSizeOrdD d ts ev) (substParamsED d ts d0)
substParamsED d ts (ECoerceSize e sub) = ECoerceSize (substParamsED d ts e) (substParamsSizeSubD d ts sub)
substParamsED d ts (ECon d0 i us ord xs kos es) =
    ECon d0 i (substParamsListD d ts us) ord (substParamsListD d ts xs) (substParamsRArgsD d ts kos) (substParamsEsD d ts es)
substParamsED d ts (ECaseMatch e r m u) = ECaseMatch (substParamsED d ts e) (substParamsD d ts r) (substParamsED d ts m) (substParamsED d ts u)
substParamsED d ts (ECaseLit e r keys alts def) = ECaseLit (substParamsED d ts e) (substParamsD d ts r) keys (substParamsEsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) alts) (substParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) def)
substParamsED d ts (ECase q e r alts) = ECase (substParamsD d ts q) (substParamsED d ts e) (substParamsD d ts r) (substParamsEsD d ts alts)
substParamsED d ts (ECaseR q i e k r alts) =
    ECaseR (substParamsD d ts q) (substParamsD d ts i) (substParamsED d ts e) (substParamsCoD d ts k) (substParamsD d ts r) (substParamsEsD d ts alts)
substParamsED d ts (ELet pi a e1 e2) =
    ELet (substParamsD d ts pi) (substParamsD d ts a) (substParamsED d ts e1) (substParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) e2)
substParamsED _ _ (ELit l) = ELit l
substParamsED c s (ESolo e) = ESolo (substParamsED c s e)
substParamsED c s (ECaseSolo e arm) = ECaseSolo (substParamsED c s e) (substParamsED c s arm)
substParamsED d ts (EFix a e) = EFix (substParamsD d ts a) (substParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) e)
substParamsED d ts (ETy t) = ETy (substParamsD d ts t)
substParamsED d ts (EAbsurd r k) = EAbsurd (substParamsD d ts r) (substParamsCoD d ts k)

-- | 'substParamsED' on each expression of a list.
substParamsEsD :: Nat -> List Arg -> List Expr -> List Expr
substParamsEsD _ _ [] = []
substParamsEsD d ts (e : es) = substParamsED d ts e : substParamsEsD d ts es

-- | 'substParamsD' or 'substParamsCoD' on an entry.
substParamsArgD :: Nat -> List Arg -> Arg -> Arg
substParamsArgD d ts (ArgTy t) = ArgTy (substParamsD d ts t)
substParamsArgD d ts (ArgCo co) = ArgCo (substParamsCoD d ts co)

-- | 'substParamsArgD' on each entry of a list.
substParamsArgsD :: Nat -> List Arg -> List Arg -> List Arg
substParamsArgsD _ _ [] = []
substParamsArgsD d ts (a : as) = substParamsArgD d ts a : substParamsArgsD d ts as

-- | 'substParams' on a kind.
substParamsKind :: List Ty -> Kind -> Kind
substParamsKind ts k = substParamsKindD Zero (tyArgs ts) k

{- | 'substParamsD' at top-level depth @Zero@ with an environment of type
entries, for example the arguments of a datatype.
-}
substParams :: List Ty -> Ty -> Ty
substParams ts t = substParamsD Zero (tyArgs ts) t

-- | 'substParams' on each type of a list.
substParamsList :: List Ty -> List Ty -> List Ty
substParamsList ts us = substParamsListD Zero (tyArgs ts) us

-- | Iterated single-variable substitution on a kind from cutoff @c@.
iterSubstKind :: Nat -> List Arg -> Kind -> Kind
iterSubstKind _ [] k = k
iterSubstKind c (u : us) k = substKind c (shiftReplN c (argRepl u)) (iterSubstKind (Succ c) us k)

-- | Iterated single-variable substitution on a type from cutoff @c@.
iterSubstTy :: Nat -> List Arg -> Ty -> Ty
iterSubstTy _ [] t = t
iterSubstTy c (u : us) t = substTy c (shiftReplN c (argRepl u)) (iterSubstTy (Succ c) us t)

-- | 'iterSubstTy' on a list of types.
iterSubstTys :: Nat -> List Arg -> List Ty -> List Ty
iterSubstTys _ [] ts = ts
iterSubstTys c (u : us) ts = substTys c (shiftReplN c (argRepl u)) (iterSubstTys (Succ c) us ts)

-- | Iterated single-variable substitution on a nominal coercion from cutoff @c@.
iterSubstCo :: Nat -> List Arg -> Co -> Co
iterSubstCo _ [] co = co
iterSubstCo c (u : us) co = substCo c (shiftReplN c (argRepl u)) (iterSubstCo (Succ c) us co)

-- | 'iterSubstCo' on a list of nominal coercions.
iterSubstCos :: Nat -> List Arg -> List Co -> List Co
iterSubstCos _ [] cos = cos
iterSubstCos c (u : us) cos = substCos c (shiftReplN c (argRepl u)) (iterSubstCos (Succ c) us cos)

-- | Iterated single-variable substitution on a kind coercion from cutoff @c@.
iterSubstKCo :: Nat -> List Arg -> KCo -> KCo
iterSubstKCo _ [] kc = kc
iterSubstKCo c (u : us) kc = substKCo c (shiftReplN c (argRepl u)) (iterSubstKCo (Succ c) us kc)

-- | Iterated single-variable substitution on a representational coercion from cutoff @c@.
iterSubstRCo :: Nat -> List Arg -> RCo -> RCo
iterSubstRCo _ [] r = r
iterSubstRCo c (u : us) r = substRCo c (shiftReplN c (argRepl u)) (iterSubstRCo (Succ c) us r)

-- | 'iterSubstRCo' on one argument of 'RCoCon'.
iterSubstRArg :: Nat -> List Arg -> RArg -> RArg
iterSubstRArg _ [] a = a
iterSubstRArg c (u : us) a = substRArg c (shiftReplN c (argRepl u)) (iterSubstRArg (Succ c) us a)

-- | 'iterSubstRArg' on a list of arguments.
iterSubstRArgs :: Nat -> List Arg -> List RArg -> List RArg
iterSubstRArgs _ [] as = as
iterSubstRArgs c (u : us) as = substRArgs c (shiftReplN c (argRepl u)) (iterSubstRArgs (Succ c) us as)

-- | Iterated single-variable substitution on a 'SubMultCo' from cutoff @c@.
iterSubstSubMultCo :: Nat -> List Arg -> SubMultCo -> SubMultCo
iterSubstSubMultCo _ [] sc = sc
iterSubstSubMultCo c (u : us) sc = substSubMultCo c (shiftReplN c (argRepl u)) (iterSubstSubMultCo (Succ c) us sc)

-- | Iterated single-variable substitution on a 'SizeOrdEv' from cutoff @c@.
iterSubstSizeOrd :: Nat -> List Arg -> SizeOrdEv -> SizeOrdEv
iterSubstSizeOrd _ [] ev = ev
iterSubstSizeOrd c (u : us) ev = substSizeOrd c (shiftReplN c (argRepl u)) (iterSubstSizeOrd (Succ c) us ev)

-- | Iterated single-variable substitution on a 'SizeSubEv' from cutoff @c@.
iterSubstSizeSub :: Nat -> List Arg -> SizeSubEv -> SizeSubEv
iterSubstSizeSub _ [] ev = ev
iterSubstSizeSub c (u : us) ev = substSizeSub c (shiftReplN c (argRepl u)) (iterSubstSizeSub (Succ c) us ev)

-- | Iterated single-variable substitution on an expression from cutoff @c@.
iterSubstE :: Nat -> List Arg -> Expr -> Expr
iterSubstE _ [] e = e
iterSubstE c (u : us) e = substE c (shiftReplN c (argRepl u)) (iterSubstE (Succ c) us e)

-- | 'iterSubstE' on a list of expressions.
iterSubstEs :: Nat -> List Arg -> List Expr -> List Expr
iterSubstEs _ [] es = es
iterSubstEs c (u : us) es = substEs c (shiftReplN c (argRepl u)) (iterSubstEs (Succ c) us es)

-- | Reverse @us@ onto @acc@.
revAppendTys :: List Ty -> List Ty -> List Ty
revAppendTys [] acc = acc
revAppendTys (u : us) acc = revAppendTys us (u : acc)

-- | Reverse a list of types (converting source parameter order to de Bruijn telescope order).
revTys :: List Ty -> List Ty
revTys ts = revAppendTys ts []

{- | The type of an alternative of a retained match: a retained function of
the uninstantiated fields @fs@ at the checked telescope-scoped field
multiplicities @pis@ (instantiated in the reversed telescope environment
@env@, starting from @tyArgs (revTys ts)@), then a function of the coercion
@i ~ C \@ts fields@, then the result @r@. @acc@ holds the reversed index forms
of the fields that the alternative has bound so far; at the top it is empty.
See Note [Retained matches] in "DHCore.Dep.Typing".
-}
altTy :: List Ty -> List Ty -> List Arg -> Ty -> Nat -> Nat -> List Ty -> Ty -> List Ty -> Ty
altTy [] [] _ i d j ts r acc = TCoArr i (TPro d j ts (revTys acc)) (shiftTy Zero r)
altTy (altPi : pis) (f : fs) env i d j ts r acc =
    TPi
        ModeP
        Required
        altPi
        (substParamsD Zero env f)
        (altTy pis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) d j (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero acc))
altTy [] (_ : _) _ _ _ _ _ _ _ = TMatchability
altTy (_ : _) [] _ _ _ _ _ _ _ = TMatchability

-- | Apply a function to a list of arguments, from left to right.
applyArgs :: Expr -> List Expr -> Expr
applyArgs f [] = f
applyArgs f (e : es) = applyArgs (EApp f e) es

-- | Reconstruct the case at one endpoint of nominal case congruence.
caseTerm :: Ty -> Ty -> Ty -> List Ty -> Expr
caseTerm q result scrut alts = ECase q (unreflect scrut) result (unreflects alts)

-- | Reconstruct one retained case with the refinement for that endpoint.
retainedCaseTerm :: Ty -> Ty -> Co -> Ty -> Ty -> List Ty -> Expr
retainedCaseTerm q i k result scrut alts = ECaseR q i (unreflect scrut) k result (unreflects alts)

-- | A universal whose only variable component is its binder kind.
type PackMarker k = TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability

-- | Carry the known package and its coercion through witness-kind conversion.
type PackKindCo k1 k2 package co = RCoPackPush (PackMarker k1) (PackMarker k2) package co

-- | Adapt a known witness at the target binder kind. Both cast forms erase.
adjustPackWitness :: Kind -> Ty -> RCo -> Ty
adjustPackWitness KType w _ = w
adjustPackWitness (KUnboxed _) w _ = w
adjustPackWitness (KTy _) w marker = TTm (ECast (unreflect w) (CoKindDom (KCoAllDom marker)))
adjustPackWitness (KFun _ _ _) w marker = TCast w (KCoAllDom marker)
adjustPackWitness (KCoFun _ _ _) w marker = TCast w (KCoAllDom marker)

-- | The target witness after a representational cast of a known package.
type PushedWitness f k1 b1 k2 w e co = adjustPackWitness k2 w (PackKindCo k1 k2 (EPack (TExists f k1 b1) w e) co)

-- | The known payload suspended at its target type.
type PushedPayload f k1 b1 k2 b2 w e co = ECastR e (RCoPackPush (instTy b1 w) (instTy b2 (PushedWitness f k1 b1 k2 w e co)) (EPack (TExists f k1 b1) w e) co)
