{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Totality probe for a context-indexed Kripke reducibility predicate
(Slice 13b-2). This module is temporary. It becomes the base of Slice 13b-3,
or it is deleted.

See Note [Kripke totality probe]. Note [Slice 13b-3 design] gives the design
of Slice 13b-3.
-}
module DHCore.Dep.Logical.KripkeProbe (
    -- * Laws of weakening, as a record
    KripkeLaws (..),

    -- * Context-indexed predicates
    NeK (..),
    ReductK (..),
    RedArrK (..),
    AtK,
    InterpPosK (..),
    InterpFieldsK (..),
    MuDataK (..),
    Red0K,
    Red0ListK,
    Red1K (..),
    NfK (..),

    -- * Functions without recursion through the predicates
    neExprK (..),
    neWkK (..),
    monoReductK (..),
    mapRedArrK (..),
    monoRedArrK (..),
    reflect0K (..),
    escape0K (..),

    -- * Functions with recursion through the predicates
    monoMuDataK (..),
    monoInterpFieldsK (..),
    monoInterpPosK (..),
    monoRed0K (..),
    monoAtRed0ListK (..),
    reify1K (..),
    mapInterpPosK (..),
    mapInterpFieldsK (..),
) where

import DHCore.Dep.Logical.Skeleton (PosCode (..), SkelTy (..), declBases (..), declCodes (..), instOpenSkels (..), skel0 (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalKind, LogicalWfCtx (..))
import DHCore.Dep.Logical.Wk (
    Wk (..),
    WkOk (..),
    compWk (..),
    wkEAt (..),
    wkEsAt (..),
    wkOkWk (..),
    wkRArgsAt (..),
    wkTyAt (..),
    wkTysAt (..),
    wkVarAt (..),
 )
import DHCore.Dep.Sig (Is (..), Lookup, RoleTable, Sig)
import DHCore.Dep.Step (Star (..), StepsTo)
import DHCore.Dep.Syntax (Expr (..), Kind (..), RArg, SlotTag, Ty (..), instTm (..))
import DHCore.Dep.Typing (Entry (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Kripke totality probe]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Slice 13b-3 needs a reducibility predicate on open terms. A predicate on
open terms has a context index, and its function clause is a Kripke
clause: it quantifies over every weakening of the context. This module
checks that the totality checker accepts these shapes before the proofs of
Slice 13b-3 depend on them.

The shapes copy "DHCore.Dep.Logical.NbE" and add the context index
@g :: List Entry@ to each predicate. A predicate has the kind
@List Entry -> Expr -> Type@.

  * 'Red0K' is a closed type family on 'SkelTy', as 'Red0' is. 'Red0ListK'
    and 'AtK' are the context-indexed 'Red0List' and 'At'.
  * 'RedArrK' is 'RedArr' with a Kripke field. The field quantifies over a
    weakening @w@, a context @g'@ and @WkOk w g' g@, and it takes
    @LogicalWfCtx sig g'@. The predicates @pa@ and @pb@ are parameters, as
    in 'RedArr'.
  * 'MuDataK', 'InterpFieldsK' and 'InterpPosK' are 'MuData',
    'InterpFields' and 'InterpPos' with the predicate environment @env@ and
    the partially applied @self@.
  * 'Red1K' is a GADT above 'Red0K', as 'Red1' is. Its Kripke fields
    return 'Red1K' at the types @wkTyAt w Zero b@ and
    @instTm (wkTyAt w (Succ Zero) b) u@.

The Kripke clause follows logrel-mltt (Abel, Öhman and Vezzosi, "Decidability
of conversion for type theory in type theory", POPL 2018): the fields
@[F]@ and @[G]@ of @_⊩¹B⟨_⟩_@ in Definition/LogicalRelation.agda quantify
over @ρ : Wk@, @Δ@, @[ρ] : ρ ∷ Δ ⊆ Γ@ and @⊢Δ : ⊢ Δ@.

The probe does not import the proofs of the laws of weakening. Each
function that needs a law takes the record 'KripkeLaws'. Part 2 of
Note [Slice 13b-3 design] gives the lemma that replaces each field. The
module has no TRUSTED or TERMINATING pragma.

Simplifications. They do not change the recursion structure:

  * A value witness is a reduction to an expression ('ReductK',
    'StepsTo'). It has no cast layers, no value judgment and no typing
    premise.
  * 'Red0K' gives 'ReductK' for the skeletons other than 'SKArr' and
    'SKCon'.
  * 'InterpPosK' has no constructors for 'PCBox', 'PCCoArr' and
    'PCCoArrR'.
  * 'Red1K' has the base case and the two function cases only.
  * The Kripke domain of 'Red1K' is @skel0 sig rt a@, for the domain @a@
    in the old context. Under 'NoTypeVarCtx', 'skelShift' makes it equal
    to the skeleton of the weakened domain. Slice 13b-3 starts with
    contexts without type variables.

Verdicts on compiler f70e121ca1 (-ddump-totality). The checker finds no
non-positive datatype. Each function is total:

  * 'monoRedArrK' composes the weakenings. It does not recurse.
  * 'monoMuDataK', 'monoInterpFieldsK' and 'monoInterpPosK' recurse through
    'IPSelfK' on first-order fields. 'IPArrK' uses 'monoRedArrK'.
  * 'monoRed0K' and 'monoAtRed0ListK' recurse on the instantiated base
    skeletons, which are not subterms of @SKCon d args@. The checker
    accepts the recursion through the callback of 'monoMuDataK', because
    'monoMuDataK' applies the callback only to fields of its argument.
  * 'reify1K' recurses on the result of the Kripke field of 'Red1K'. The
    field returns 'Red1K', so the result is a structural subterm (GHC
    Note [Higher-order structural subterms and Acc] in
    GHC.Tc.Gen.Totality.Subterm).
  * 'mapInterpPosK' and 'mapInterpFieldsK' recurse on the 'PosCode'.

The module has no map that changes the environment of a whole 'MuDataK'
value. Such a map recurses into 'MuDataK' at 'IPSelfK' below an 'IPArrK',
and the checker reports it unknown ("recursion does not decrease"). Two
obstacles are present, and each one alone gives the unknown verdict:

  * The field of 'RedArrK' returns the parameter @pb@, so the result of
    the field is not a structural subterm.
  * The map passes itself as the @self@ callback, and 'mapInterpPosK'
    applies the callback under the lambda of 'mapRedArrK'. The checker
    does not track a callback that a map applies under a lambda.

The repro "repros/KripkeHoDescentNotTracked.hs" shows each obstacle alone
('walkA', 'idMuC'), and a total form without both ('idMuC2', 'idPosC2').
Slice 13b-3 does not need such a map. "DHCore.Dep.Logical.NbE" converts
one field at a time ('toInterpPos', 'fromInterpPos'). The conversion
recurses on a 'DeclBoundPosCode' witness for the code, and it does not
change the @self@ position. 'mapInterpPosK' here recurses on the
'PosCode' in the same way. With these shapes, no
function can re-enter 'MuDataK' at 'IPSelfK' below an 'IPArrK' by
recursion on the value. Monotonicity does not need this, because the
monotonicity of a function predicate is a composition of weakenings.
-}

{- Note [Slice 13b-3 design]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This Note gives the design of Slice 13b-3 (open-term normalization). Step
13b-3a is in "DHCore.Dep.Logical.Neutral" and
"DHCore.Dep.Logical.WkStep". Steps 13b-3b and 13b-3c are in
"DHCore.Dep.Logical.Open.Steps", "DHCore.Dep.Logical.Open.Relation",
"DHCore.Dep.Logical.Open.Mono" and "DHCore.Dep.Logical.Open.Elim". The
signatures of steps 13b-3d and 13b-3e are targets. The code can refine
their indices.

Aim. A term with a 'LogicalHasType' derivation in a well-formed logical
context reduces to a weak head normal form: a value or a neutral term
(PLAN.md, Slice 13b-3). Reification goes to weak head normal form only.
It does not go under a binder, as 'NfK' does. A normal form under a binder
of kind 'KType' is outside the class of contexts below.

Contexts. The relation is indexed by a target context @gt@ with
@NoTypeVarCtx gt@ and @NoCoer gt@: @gt@ has no entry @EType KType@ and no
coercion variable. The context @g@ of
the derivation has no restriction. The fundamental theorem takes a
semantic substitution from @g@ to @gt@, as 'fundamental' in
"DHCore.Dep.Logical.NbE" takes a 'CloseSub' from @g@ to @[]@. Thus the
case @ETLam tm KType body@ puts a type of @gt@ for the bound variable,
and @gt@ gets no type variable. Each Kripke field quantifies over a world
@World sig w g' gt@. A world holds @WkExt w g' gt@, @LogicalWfCtx sig g'@,
@NoTypeVarCtx g'@ and @NoCoer g'@ (Note [The open relation] in
"DHCore.Dep.Logical.Open.Relation"). 'skelWk' needs 'NoTypeVarCtx' to
change @skel0 sig rt (wkTyAt w c t)@ to @skel0 sig rt t@. The fields of
the probe do not have this premise.

Coercion variables. 'progressOpen' needs 'NoCoer'. This is the
restriction of the thesis (Eisenberg, section 5.10). Lemma C.74
(Consistency): "If Γ contains only irrelevant type variable bindings and
Σ;Γ ⊢co γ : τ1 ∼ τ2 then τ1 ∝ τ2." The text after it: "We restrict Γ not
to have any coercion variables bound. Otherwise, a coercion assumption
might relate, say, Int and Bool and we would be unable to prove
consistency." Theorem C.78 (Progress) has the same restriction. Thus the
theorem excludes the contexts that bind a coercion variable. In such a
context a cast of a constructor by a coercion variable can be stuck, and
it is neither a value nor neutral. A neutral form for a cast that a
coercion variable blocks is a follow-up in PLAN.md, as are type
variables of kind 'KType'.

Worlds. A world is an extension of the target: new entries at the head.
'WkExt' is 'WkOk' without 'WkLift' (logrel-mltt's @_∷_⊆_@ with @step@
only):

  data WkExt w g' g where
    ExtId :: WkExt WkId g g
    ExtStep :: foreach (en :: Entry) -> WkExt w g' g -> WkExt (WkStep w) (en : g') g

Extensions are sufficient. Reification stops at weak head normal form, so
no proof weakens a target context below one of its binders. The
composition of two extensions is an extension, and an extension is a
'WkOk', so 'compWkOk' and the folds of "DHCore.Dep.Logical.WkTyping"
apply. With extensions, list D needs only an insertion at the head of the
target (part 5). The probe quantifies over 'WkOk'. The totality shape is
the same, because the premise does not mention the predicate.

Part 1: the relation.

The relation copies the closed relation of "DHCore.Dep.Logical.NbE" and
adds the context index @g :: List Entry@, as the probe does. The probe
has five simplifications. The relation changes them as follows.

  * Neutral constructors. Each Level-0 combinator ('RedMatch',
    'RedMult', 'RedPrim', 'RedArr', 'RedBox', 'RedCoArr' and
    'RedCoArrR'), 'MuData' and 'Red1' gets one constructor for an
    expression that reduces to a neutral term, as 'MuNeK' does:

      RANe :: NeVal sig g e -> RedArrO sig pa pb g e
      R1Ne :: NeVal sig g e -> Red1O sig rt t g e

    'NeVal' is a neutral reduct behind cast layers, in the form of
    'ConVal'. Thus the cast closure adds one layer and takes no step.
    'forceNeVal' reduces the layers to a neutral term (Note [Neutral
    reducts with cast layers] in "DHCore.Dep.Logical.Neutral").

    Then reflection is a case split without recursion (part 3). The other
    design is reflection by recursion on the type, as in logrel-mltt. At
    'Red1' that recursion goes to @instTm (wkTyAt w (Succ Zero) b) u@,
    which is not a subterm of @TPi tm vis mp a b@. Thus it needs a
    reducibility relation for Level-1 types with Kripke fields, and a
    fundamental theorem for types. The neutral constructors make both
    unnecessary. The cost is one clause in each eliminator. An
    elimination of a neutral term is neutral, so the clause applies
    'reflect0' at the skeleton of the result. The codomain of 'RedArr' is
    a parameter @pb@, so this clause is possible only at 'Red0O'. Thus the
    function fields of a data value go through 'fromInterpPos' to 'Red0O'
    before an application, as in the closed proof. 'fromInterpPos' and
    the cast invariance of 'InterpPos' keep 'RANe' as 'RANe'. They need no
    reflection into 'InterpPos' or 'At'.
  * Value witnesses. The witnesses keep their cast layers ('ArrVal',
    'BoxVal', 'CoArrVal' and 'CoArrRVal'). @StepsTo sig g@ and
    @NonCastSteps sig g@ replace the closed traces.
  * Kripke fields. Each elimination field quantifies over an extension,
    as 'RedArrK' quantifies over a weakening. These are the fields of 'RedArr', 'RedBox',
    'RedCoArr' and 'RedCoArrR', and of 'R1AllType', 'R1AllIdx', 'R1Arr',
    'R1Pi', 'R1CoArr' and 'R1CoArrR'. A field applies the weakened reduct
    @wkEAt w Zero f@. The premises of the closed fields move to the world
    @g'@: @HasType sig g' (EApp (wkEAt w Zero f) u) res@,
    @LogicalKind sig g' L0 u KType@ ('R1AllType'),
    @HasKind sig g' t (KTy (wkTyAt w Zero a))@ ('R1AllIdx') and
    @CoHas sig g' co (wkTyAt w Zero t1) (wkTyAt w Zero t2)@ ('R1CoArr').
    The result type is @wkTyAt w Zero b@ for 'R1Arr'. For a binder it is
    'instTy', 'instTm', 'instCo' or 'instRCo' of @wkTyAt w (Succ Zero) b@.
    'R1Base' takes @LogicalRuntimeType sig g L0 t@.
  * 'InterpPos' gets the constructors for 'PCBox', 'PCCoArr' and
    'PCCoArrR'.
  * 'Red1O' has the seven closed constructors and 'R1Ne'. 'RedAtO' is
    'RedAt' with the context index.

The verdicts of the probe apply. Each Kripke field returns 'Red1O' or a
parameter of a combinator without recursion. Monotonicity composes
weakenings and does not recurse through a field.

Part 2: the lemmas that replace 'KripkeLaws'.

  * 'lawCompWkOk': 'compWkExt' (new). The composition of two extensions
    is an extension, by induction on the first. For 'WkOk' the law is
    'compWkOk' ("DHCore.Dep.Logical.Wk").
  * 'lawWkCompE': 'wkCompE'. The probe states the law in the opposite
    direction. A match @case wkCompE w1 w2 Zero lam of Refl@ rewrites in
    both directions, so 'sym' is not necessary.
  * 'lawWkVar', 'lawWkApp', 'lawWkCon', 'lawWkEsNil' and 'lawWkEsCons':
    'wkEAtVar', 'wkEAtApp', 'wkEAtCon', 'wkEsAtNil' and 'wkEsAtCons'
    ("DHCore.Dep.Logical.WkCommute"). These lemmas retain only the
    weakening. The caller gives the cutoff and the fields by type
    application, for example @wkEAtApp \@Zero \@f \@u w@. This erased
    form is sufficient. In each planned use, the fields are retained
    variables or expressions of them. The design needs no retained form.
  * 'lawStepsWk': 'stepsWkChain', a fold of 'traceWk' along 'WkChain'
    ("DHCore.Dep.Logical.WkStep"). An extension gives a chain through
    'WkOk' and 'wkOkChain'. 'traceWk' retains the signature, the context
    and the source expression. 'WkChainStep' holds the context of each
    step, so the fold retains only the signature and the expression:

      stepsWkChain ::
          foreach (sig :: Sig) (c :: Nat) (w :: Wk) (e :: Expr) ->
          WkChain c w g' g ->
          StepsTo sig g e v ->
          StepsTo sig g' (wkEAt w c e) (wkEAt w c v)

    Thus each monotonicity lemma retains the expression. The probe law
    has it erased.

The relation uses more folds along 'WkChain' (step 13b-3a). They are
'hasTypeWkChain' for the kernel 'HasType' ("DHCore.Dep.Logical.WkTyping"),
'valueWkChain', 'nonCastWkChain' and 'readyWkAt'
("DHCore.Dep.Logical.WkStep"), and 'neWkChain'
("DHCore.Dep.Logical.Neutral"). "DHCore.Dep.Logical.WkTyping" also has
the folds for the kind and coercion judgments and for the logical
judgments.

Part 3: neutral terms, reflection and reification.

The neutral terms follow the congruence rules of 'Step' that stop at a
neutral subterm: 'SAppL', 'STAppL', 'SCoAppL', 'SCoAppLR', 'SCastCong',
'SCastRCong', 'SCaseScrut', 'SCaseRScrut', 'SCaseMatchScrut',
'SCaseLitScrut' and 'SConField'.

  data Ne sig g e where
    NeVar :: LookupEntry g x en -> Ne sig g (EVar x)
    -- NeApp, NeTApp, NeCoApp, NeCoAppR: a neutral head.
    -- NeCase, NeCaseR, NeCaseMatch, NeCaseLit: a neutral scrutinee.
    -- NeCast, NeCastR: a neutral that is not a cast ('isCast').
    -- NeConField: a constructor whose first primitive field that is
    --   not a literal is neutral.

'NeConField' is necessary. 'LWCTermPrim' allows a variable of a
primitive type. A constructor with this variable in a 'TagPrim' slot
does not step, because 'SConField' needs a step of the field. It is not a
value, because 'VCon' needs 'FieldsReady' with 'ELit'. The premise of
'NeVar' makes @Ne sig [] e@ empty. An entry 'ETypeR' needs no other
form: @unreflect (TVar x)@ is @EVar x@.

The rules that push a cast or fuse two casts do not apply to a neutral
term. Each push rule ('SPushRApp', 'SPushRTApp', 'SPushRCoApp', 'SPush',
'SPushRCon' and the others) needs a lambda, a value or a constructor with
'FieldsReady' below the cast. The fusion rules ('SCastTrans',
'SCastNomR', 'SCastRNom' and 'SCastRTrans') need a cast below the cast,
and the premise of 'NeCast' and 'NeCastR' excludes it. A lemma states
this:

  neStuck :: Ne sig g n -> Step sig g n n' -> Void

  data Whnf sig g e where
    WhnfVal :: foreach (v :: Expr) -> StepsTo sig g e v -> Value sig g v -> Whnf sig g e
    WhnfNe :: foreach (n :: Expr) -> StepsTo sig g e n -> Ne sig g n -> Whnf sig g e

  reflect0 ::
      foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) ->
      NeVal sig g e -> Red0O sig rt s g e
  reify0 ::
      foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
      WfSig sig -> NoCoer g ->
      foreach (s :: SkelTy) (e :: Expr) ->
      HasType sig g e a -> Red0O sig rt s g e -> Whnf sig g e
  reify1 ::
      foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
      WfSig sig -> NoCoer g ->
      foreach (t :: Ty) (e :: Expr) ->
      HasType sig g e a -> Red1O sig rt t g e -> Whnf sig g e

'reflect0' splits on the skeleton and uses the neutral constructor of
the combinator. Reflection at Level 1 is the constructor 'R1Ne'. 'reify0'
forces the cast layers of a constructor value, as 'forceConValNorm'
does, and the layers of a 'NeVal' with 'forceNeVal'. The fields of a
constructor value are ready. The constructor case of 'fundamentalO' gives
'NeConField' when a primitive field reduces to a neutral term. The
eliminators of "DHCore.Dep.Logical.Open.Elim" take the identity world
@World sig WkId g g@, the argument of the Kripke field.

Part 4: the fundamental theorem.

  -- 'SemHit' with the target @gt@ in place of @[]@: a 'Hit', a
  -- 'LogicalTypeHit' and a semantic part, all at @gt@.
  data SemHitO sig rt gt k0 e0 en

  data SemSub sig rt gt sl g where
    SSNil :: SemSub sig rt gt SLNil []
    SSCons ::
        SemSub sig rt gt rest g ->
        SemHitO sig rt gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) ->
        SemSub sig rt gt (SLCons k0 e0 rest) (en : g)

  semSubToSubOk :: SemSub sig rt gt sl g -> SubOk sig gt sl g
  semSubWk ::
      RolesSig sig rt ->
      World sig w gt' gt ->
      SemSub sig rt gt sl g -> SemSub sig rt gt' (wkSL w sl) g
  semSubId ::
      RolesSig sig rt ->
      World sig WkId g g -> IdFixes g -> SemSub sig rt g (idSL g) g

'SemHitO', 'SemSub', 'semSubWk' and 'semSubId' are in
"DHCore.Dep.Logical.Open.SemSub" (Note [Semantic substitutions] there).
The semantic part of an 'ERet' or 'ETypeR' entry also holds the 'L0'
kinding of its type at @gt@. The weakening needs it for the skeleton.

  fundamentalO ::
      foreach (sig :: Sig) (rt :: RoleTable) ->
      WfSig sig -> LogicalSig sig -> LeastRoles sig rt ->
      foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (e :: Expr) (a :: Ty) ->
      World sig WkId gt gt ->
      SemSub sig rt gt sl g ->
      LogicalHasType sig g lvl e a ->
      RedAtO sig rt lvl (actTyAt (lenEntries gt) Zero sl a) gt (actEAt (lenEntries gt) Zero sl e)

  logicalWhnf ::
      foreach (sig :: Sig) (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) ->
      LogicalWfSig sig -> NoTypeVarCtx g -> LogicalWfCtx sig g -> NoCoer g ->
      IdFixes g ->
      actEAt (lenEntries g) Zero (idSL g) e :~: e ->
      actTyAt (lenEntries g) Zero (idSL g) a :~: a ->
      LogicalHasType sig g lvl e a -> Whnf sig g e

The two equations are the identity law of the action (part 5) on @e@
and @a@. They are hypotheses, in the style of 'IdFixes' in 'idSub'.
'logicalWhnf' also takes 'IdFixes' @g@ for 'semSubId'. Step 13b-3e
replaces it by 'idFixes' from 'SortedCtx' when the result-type step of
the sortedness work lands.
Follow-up 13b-4b proves them from the sortedness of the kernel
judgments. The Kripke fields keep the premises 'LogicalWfCtx',
'NoTypeVarCtx' and 'NoCoer' only.

'semSubId' uses 'reflect0' and 'R1Ne' for the term entries. It uses
the lookup for the entries of index types. A target with 'NoCoer' has no
coercion entries. 'logicalWhnf' applies 'fundamentalO' to 'semSubId',
then the two identity equations, then 'reify0' or 'reify1'. At @g = []@, 'Ne' is empty, so
'Whnf' gives a closed value.

A binder case (for example 'ELam') builds a Kripke field. For an
extension @w@ from @gt@ to @g'@ and an argument @u@, the field extends
@semSubWk w s@ by @u@. List D (part 5) then equates the weakened body
@wkEAt w (Succ Zero) (actEAt n (Succ Zero) sl body)@ with
@actEAt n' (Succ Zero) (wkSL w sl) body@. Here @n@ and @n'@ are the
lengths of @gt@ and @g'@. Then 'SBeta' gives the body under the extended
substitution, as in the closed proof.

Part 5: list D and the action of Slice 13b-4.

List D commutes an extension of the target with the action:

  wkActX ::
      WkExt w gt' gt ->
      wkXAt w c (actXAt (lenEntries gt) c sl x) :~: actXAt (lenEntries gt') c (wkSL w sl) x

@wkSL w@ weakens each replacement at cutoff 'Zero' (Note [List D] in
"DHCore.Dep.Logical.Open.SemSub"). The proof is an induction on 'WkExt'.
'ExtId' uses 'wkSLId'. 'ExtStep' uses the induction hypothesis and
'wkSLStep', then the law for one insertion at the head of the target
from "DHCore.Dep.Logical.SubActionWk":

  actTyShiftSL ::
      foreach (c :: Nat) (n :: Nat) (sl :: SubList) (x :: Ty) ->
      actTyAt (Succ n) c (shiftSL sl) x :~: shiftTy c (actTyAt n c sl x)

The laws 'actKindShiftSL', 'actEShiftSL' and 'actEntryShift' are the
same law for the other sorts. 'wkTyAt' at 'WkStep' is 'shiftTy' at the
same cutoff, so each step uses the law one time. The Kripke fields need
list D for 'Expr' and 'Ty' (a binder body and its type) and 'Kind' (the
kind of 'TAll'). List D for 'Entry' is also proved, but 'semSubWk' does
not use it: it weakens one entry at a time with 'actEntryShift'.

List D does not need an insertion at a depth @i > 0@ in the target. Only
'WkLift' gives such an insertion, and a world has no 'WkLift'. If the
worlds are general 'WkOk' derivations, list D needs the law for an
insertion at depth @i@. In that law the result shifts at @c + i@ and the
replacements shift at @i@. Its nil case needs
@shiftX (c + i) (shiftXAtN n c x) :~: shiftXAtN (Succ n) c x@ for
@i <= n@. That form also needs the action of 'Wk' on 'Repl'. It is about
200 lines.

List D and the fundamental theorem need these parts of the action of
Slice 13b-4:

  * 'actXAt', 'shiftXAtN', 'actXShift' and 'actXSubst' (for the
    instantiation in the binder cases), in "DHCore.Dep.Logical.SubAction";
  * 'shiftSL' and the laws above, in "DHCore.Dep.Logical.SubActionWk";
  * 'idSL', 'idK', 'idE' and the variable hits, for 'semSubId';
  * the identity law on a typed term and its type, for 'logicalWhnf':
    @actEAt (lenEntries g) Zero (idSL g) e :~: e@, and the same law for
    @a@. The action of 'idSL' is the identity only on well-sorted syntax,
    so the law needs the typing derivation. Slice 13b-4 takes the law for
    the entries of a context as the hypothesis 'IdFixes', and follow-up
    13b-4b proves it. 'logicalWhnf' takes the law for its term and its
    type as hypotheses, and 13b-4b proves them too;
  * the commutation of the action with each constructor of the logical
    fragment at a general target length ('closeEAtLam' and the other
    commutations of @close*At@ are the instances at length 0);
  * the variable case of the action, the open form of 'closeVar';
  * the kernel typing along 'SubOk' ('hasTypeSubstList' and the related
    lemmas in "DHCore.Dep.Logical.SubstCompose"), the open forms of
    'closeHasType' and the related lemmas.

Part 6: expected size.

The closed sections of "DHCore.Dep.Logical.NbE" have these lengths in
lines: Section 2 (Level-0 combinators) 546, Section 3 (data and 'Red1')
331, Section 4 (cast invariance and Level-0 eliminators) 750, Section 6
(closing substitutions) 983, Section 7 (fundamental theorem) 2014. The
open development copies Sections 1 to 5 and 7 with the context index.
The action of Slice 13b-4 replaces Section 6.

  * 13b-3a, operational layer: 'Ne', 'Whnf' and the folds of part 2.
    About 400 lines (done: 393 lines in two new modules, and 25 lines in
    "DHCore.Dep.Logical.WkTyping").
  * 13b-3b, relation: the combinators, the data predicates and 'Red1O'
    (about 1050), monotonicity (about 450), cast invariance and the
    eliminators (about 850). About 2350 lines (done: about 2900 lines.
    "DHCore.Dep.Logical.Open.Steps" has 328, Relation 1040, Mono 573 and
    Elim about 900. 'NeVal' adds about 100 lines to
    "DHCore.Dep.Logical.Neutral").
  * 13b-3c, reflection and reification. About 350 lines (done: about 80
    lines in "DHCore.Dep.Logical.Open.Elim". The neutral constructors
    make reflection a case split and reification a case split with one
    forcing lemma).
  * 13b-3d, substitutions: 'WkExt' with its composition and its
    conversion to 'WkOk', and list D (about 120), 'SemHitO' and 'SemSub'
    with weakening and identity (about 350), the closed parts of
    Section 5 ('red1ToRed0' and regularity, about 300). About 800 lines.
    'red1ToRed0' is in "DHCore.Dep.Logical.Open.Regularity". The
    regularity lemma 'logicalRegularity0' of "DHCore.Dep.Logical.NbE" is
    already stated at a general context, and NbE exports it.
  * 13b-3e, 'fundamentalO' (about 2300) and 'logicalWhnf' (about 150).
    About 2450 lines.

The total is about 6400 lines (5500 to 7500). Steps a to c do not need
the action of Slice 13b-4. Steps d and e need it.

List D is within the limit in PLAN.md, Slice 13b-4 (150 lines for the
commutation of weakening with closing), because the worlds are
extensions. With general worlds it is about 200 lines, over the limit.

The open development is a copy of the closed one, because Slice 13b-3
does not change "DHCore.Dep.Logical.NbE". The open modules also copy
helpers that NbE does not export: 'algDeclVal'
("DHCore.Dep.Logical.Open.Elim") has no context, and 'castConSlotsOk' and
'castRConSlotsOk' (Elim) are stated at a general context. 'appLamRArg'
("DHCore.Dep.Logical.Open.Regularity") generalizes the function of NbE
to a general context. The later trial (the closed theorems as the case
of the empty context) can remove the copies. A trial after Slice 13b-3 gets
the closed theorems as the instance @gt = []@: 'Ne' is empty there, so
'Whnf' gives 'NormalizesTo'. If the closed public theorems follow, the
trial removes Sections 2, 3, 4 and 7 of NbE (3641 lines) and the parts of
Sections 5 and 6 that only the closed proof uses. Adopt the trial only if
it removes more lines than it adds.
-}

{- | The laws of weakening that the probe uses, as a record. Part 2 of
Note [Slice 13b-3 design] gives the lemma that replaces each field.
See Note [Kripke totality probe].
-}
type KripkeLaws :: Sig -> Type
data KripkeLaws sig where
    KripkeLaws ::
        { lawCompWkOk ::
            forall {g1 :: List Entry} {g2 :: List Entry}.
            foreach (w1 :: Wk) (w2 :: Wk) (g :: List Entry) ->
            WkOk w1 g2 g1 ->
            WkOk w2 g1 g ->
            WkOk (compWk w1 w2) g2 g
        , lawWkCompE ::
            foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (e :: Expr) ->
            wkEAt w1 c (wkEAt w2 c e) :~: wkEAt (compWk w1 w2) c e
        , lawWkVar ::
            foreach (w :: Wk) (c :: Nat) (x :: Nat) ->
            wkEAt w c (EVar x) :~: EVar (wkVarAt w c x)
        , lawWkApp ::
            foreach (w :: Wk) (c :: Nat) (f :: Expr) (u :: Expr) ->
            wkEAt w c (EApp f u) :~: EApp (wkEAt w c f) (wkEAt w c u)
        , lawWkCon ::
            foreach (w :: Wk) (c :: Nat) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
            wkEAt w c (ECon d j ts ord xs kos es) :~: ECon d j (wkTysAt w c ts) ord (wkTysAt w c xs) (wkRArgsAt w c kos) (wkEsAt w c es)
        , lawWkEsNil ::
            foreach (w :: Wk) (c :: Nat) ->
            wkEsAt w c [] :~: []
        , lawWkEsCons ::
            foreach (w :: Wk) (c :: Nat) (e :: Expr) (es :: List Expr) ->
            wkEsAt w c (e : es) :~: (wkEAt w c e : wkEsAt w c es)
        , lawStepsWk ::
            forall {g :: List Entry} {g' :: List Entry} {e :: Expr} {v :: Expr}.
            foreach (w :: Wk) ->
            WkOk w g' g ->
            StepsTo sig g e v ->
            StepsTo sig g' (wkEAt w Zero e) (wkEAt w Zero v)
        } ->
        KripkeLaws sig

-- | A neutral expression: a variable applied to arguments.
type NeK :: Expr -> Type
data NeK e where
    NeVar :: Is x -> NeK (EVar x)
    NeApp :: NeK n -> Is u -> NeK (EApp n u)

-- | The expression reduces in @g@ to the expression @v@.
type ReductK :: Sig -> List Entry -> Expr -> Type
data ReductK sig g e where
    ReductK :: Is v -> StepsTo sig g e v -> ReductK sig g e

-- | The function predicate with a Kripke field.
type RedArrK :: Sig -> (List Entry -> Expr -> Type) -> (List Entry -> Expr -> Type) -> List Entry -> Expr -> Type
data RedArrK sig pa pb g e where
    RedArrK ::
        Is lam ->
        StepsTo sig g e lam ->
        ( forall (w :: Wk) (g' :: List Entry) (u :: Expr).
          WkOk w g' g ->
          LogicalWfCtx sig g' ->
          Is u ->
          pa g' u ->
          pb g' (EApp (wkEAt w Zero lam) u)
        ) ->
        RedArrK sig pa pb g e

-- | Closed predicate lookup into a list of context-indexed predicates.
type family AtK (sig :: Sig) (env :: List (List Entry -> Expr -> Type)) (n :: Nat) :: List Entry -> Expr -> Type where
    AtK _ (p : _) Zero = p
    AtK sig (_ : ps) (Succ n) = AtK sig ps n
    AtK sig [] _ = ReductK sig

-- | Strictly positive interpretation of one 'PosCode' field.
type InterpPosK :: Sig -> List (List Entry -> Expr -> Type) -> (List Entry -> Expr -> Type) -> PosCode -> List Entry -> Expr -> Type
data InterpPosK sig env self code g e where
    IPBaseK :: Is n -> AtK sig env n g e -> InterpPosK sig env self (PCBase n) g e
    IPSelfK :: self g e -> InterpPosK sig env self PCSelf g e
    IPArrK :: RedArrK sig (AtK sig env n) (InterpPosK sig env self cod) g e -> InterpPosK sig env self (PCArr n cod) g e

-- | Pointwise 'InterpPosK' across the fields of a constructor.
type InterpFieldsK :: Sig -> List (List Entry -> Expr -> Type) -> (List Entry -> Expr -> Type) -> List PosCode -> List Entry -> List Expr -> Type
data InterpFieldsK sig env self codes g es where
    IFNilK :: InterpFieldsK sig env self [] g []
    IFConsK ::
        InterpPosK sig env self code g e ->
        InterpFieldsK sig env self codes g es ->
        InterpFieldsK sig env self (code : codes) g (e : es)

-- | Strictly positive inductive predicate for the datatype @d@.
type MuDataK :: Sig -> RoleTable -> Nat -> List (List Entry -> Expr -> Type) -> List (List PosCode) -> List Entry -> Expr -> Type
data MuDataK sig rt d env codes g e where
    MkMuDataK ::
        forall sig rt d env codes g e.
        foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) ->
        Lookup codes j conCodes ->
        StepsTo sig g e (ECon d j ts ord xs kos es) ->
        InterpFieldsK sig env (MuDataK sig rt d env codes) conCodes g es ->
        MuDataK sig rt d env codes g e
    MuNeK :: NeK n -> StepsTo sig g e n -> MuDataK sig rt d env codes g e

-- | Closed Level-0 predicate family on 'SkelTy'.
type family Red0K (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) :: List Entry -> Expr -> Type where
    Red0K sig _ SKMatch = ReductK sig
    Red0K sig _ SKMult = ReductK sig
    Red0K sig _ (SKPrim _) = ReductK sig
    Red0K sig rt (SKArr a b) = RedArrK sig (Red0K sig rt a) (Red0K sig rt b)
    Red0K sig _ (SKBox _) = ReductK sig
    Red0K sig _ (SKCoArr _) = ReductK sig
    Red0K sig _ (SKCoArrR _) = ReductK sig
    Red0K sig rt (SKCon d args) =
        MuDataK sig rt d (Red0ListK sig rt (instOpenSkels args (declBases sig rt d))) (declCodes sig rt d)

-- | Map 'Red0K' over a list of 'SkelTy's.
type family Red0ListK (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) :: List (List Entry -> Expr -> Type) where
    Red0ListK _ _ [] = []
    Red0ListK sig rt (s : ss) = Red0K sig rt s : Red0ListK sig rt ss

-- | Level-1 predicate above 'Red0K', with Kripke function clauses.
type Red1K :: Sig -> RoleTable -> Ty -> List Entry -> Expr -> Type
data Red1K sig rt t g e where
    R1BaseK :: Red0K sig rt (skel0 sig rt t) g e -> Red1K sig rt t g e
    R1ArrK ::
        Is lam ->
        StepsTo sig g e lam ->
        LogicalKind sig g L0 a KType ->
        ( forall (w :: Wk) (g' :: List Entry) (u :: Expr).
          WkOk w g' g ->
          LogicalWfCtx sig g' ->
          Is u ->
          Red0K sig rt (skel0 sig rt a) g' u ->
          Red1K sig rt (wkTyAt w Zero b) g' (EApp (wkEAt w Zero lam) u)
        ) ->
        Red1K sig rt (TArr tm mf mp a b) g e
    R1PiK ::
        Is lam ->
        StepsTo sig g e lam ->
        LogicalKind sig g L0 a KType ->
        ( forall (w :: Wk) (g' :: List Entry) (u :: Expr).
          WkOk w g' g ->
          LogicalWfCtx sig g' ->
          Is u ->
          Red0K sig rt (skel0 sig rt a) g' u ->
          Red1K sig rt (instTm (wkTyAt w (Succ Zero) b) u) g' (EApp (wkEAt w Zero lam) u)
        ) ->
        Red1K sig rt (TPi tm vis mp a b) g e

{- | Normal-form evidence: the expression reduces, and a function reduces to
an expression whose application to a fresh variable has normal-form
evidence.
-}
type NfK :: Sig -> List Entry -> Expr -> Type
data NfK sig g e where
    NfReductK :: ReductK sig g e -> NfK sig g e
    NfFunK ::
        Is lam ->
        StepsTo sig g e lam ->
        NfK sig (en : g) (EApp (wkEAt (WkStep WkId) Zero lam) (EVar Zero)) ->
        NfK sig g e

-- | The expression of a neutral term.
neExprK :: NeK e -> Is e
neExprK (NeVar (Is x)) = Is (EVar x)
neExprK (NeApp n (Is u)) = case neExprK n of Is f -> Is (EApp f u)

-- | Weakening of a neutral term.
neWkK :: KripkeLaws sig -> foreach (w :: Wk) -> NeK e -> NeK (wkEAt w Zero e)
neWkK laws w (NeVar (Is x)) = case lawWkVar laws w Zero x of
    Refl -> NeVar (Is (wkVarAt w Zero x))
neWkK laws w (NeApp n (Is u)) = case neExprK n of
    Is f -> case lawWkApp laws w Zero f u of
        Refl -> NeApp (neWkK laws w n) (Is (wkEAt w Zero u))

-- | Monotonicity of 'ReductK'.
monoReductK :: KripkeLaws sig -> foreach (w :: Wk) -> WkOk w g' g -> ReductK sig g e -> ReductK sig g' (wkEAt w Zero e)
monoReductK laws w wo (ReductK (Is v) st) = ReductK (Is (wkEAt w Zero v)) (lawStepsWk laws w wo st)

-- | Functoriality of 'RedArrK': contravariant in the domain, covariant in the codomain.
mapRedArrK ::
    (forall (g0 :: List Entry) (e0 :: Expr). pa2 g0 e0 -> pa1 g0 e0) ->
    (forall (g0 :: List Entry) (e0 :: Expr). pb1 g0 e0 -> pb2 g0 e0) ->
    RedArrK sig pa1 pb1 g e ->
    RedArrK sig pa2 pb2 g e
mapRedArrK f h (RedArrK lam st fn) = RedArrK lam st (\wo wf iu pu -> h (fn wo wf iu (f pu)))

{- | Monotonicity of 'RedArrK'. The Kripke field composes the weakenings
('lawCompWkOk', 'lawWkCompE'). There is no recursion into @pa@ or @pb@.
-}
monoRedArrK ::
    KripkeLaws sig ->
    foreach (w2 :: Wk) (g :: List Entry) ->
    WkOk w2 g1 g ->
    RedArrK sig pa pb g e ->
    RedArrK sig pa pb g1 (wkEAt w2 Zero e)
monoRedArrK laws w2 g wo2 (RedArrK (Is lam) st fn) =
    RedArrK
        (Is (wkEAt w2 Zero lam))
        (lawStepsWk laws w2 wo2 st)
        ( \wo1 wf iu pu -> case wkOkWk wo1 of
            Is w1 -> case lawWkCompE laws w1 w2 Zero lam of
                Refl -> fn (lawCompWkOk laws w1 w2 g wo1 wo2) wf iu pu
        )

-- | Reflection of a neutral term into 'Red0K' (structural on 'SkelTy').
reflect0K ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    KripkeLaws sig ->
    foreach (s :: SkelTy) ->
    NeK e ->
    Red0K sig rt s g e
reflect0K _ _ _ SKMatch ne = ReductK (neExprK ne) StarRefl
reflect0K _ _ _ SKMult ne = ReductK (neExprK ne) StarRefl
reflect0K _ _ _ (SKPrim _) ne = ReductK (neExprK ne) StarRefl
reflect0K sig rt laws (SKArr _ b) ne =
    RedArrK
        (neExprK ne)
        StarRefl
        ( \wo _ iu _ -> case wkOkWk wo of
            Is w -> reflect0K sig rt laws b (NeApp (neWkK laws w ne) iu)
        )
reflect0K _ _ _ (SKBox _) ne = ReductK (neExprK ne) StarRefl
reflect0K _ _ _ (SKCoArr _) ne = ReductK (neExprK ne) StarRefl
reflect0K _ _ _ (SKCoArrR _) ne = ReductK (neExprK ne) StarRefl
reflect0K _ _ _ (SKCon _ _) ne = MuNeK ne StarRefl

-- | The reduct of a 'Red0K' witness (no recursion).
escape0K :: foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) -> Red0K sig rt s g e -> ReductK sig g e
escape0K _ _ SKMatch r = r
escape0K _ _ SKMult r = r
escape0K _ _ (SKPrim _) r = r
escape0K _ _ (SKArr _ _) (RedArrK lam st _) = ReductK lam st
escape0K _ _ (SKBox _) r = r
escape0K _ _ (SKCoArr _) r = r
escape0K _ _ (SKCoArrR _) r = r
escape0K _ _ (SKCon d _) (MkMuDataK j ts ord xs kos es _ _ st _) = ReductK (Is (ECon d j ts ord xs kos es)) st
escape0K _ _ (SKCon _ _) (MuNeK ne st) = ReductK (neExprK ne) st

{- | Monotonicity of 'MuDataK'. The recursion goes through 'IPSelfK'. The
callback gives monotonicity of the predicates of the environment.
-}
monoMuDataK ::
    KripkeLaws sig ->
    foreach (d :: Nat) (w :: Wk) (g :: List Entry) ->
    WkOk w g' g ->
    (forall (n :: Nat) (e0 :: Expr). Is n -> AtK sig env n g e0 -> AtK sig env n g' (wkEAt w Zero e0)) ->
    MuDataK sig rt d env codes g e ->
    MuDataK sig rt d env codes g' (wkEAt w Zero e)
monoMuDataK laws d w g wo mono (MkMuDataK j ts ord xs kos es conCodes lc st ifs) =
    case lawWkCon laws w Zero d j ts ord xs kos es of
        Refl ->
            MkMuDataK
                j
                (wkTysAt w Zero ts)
                ord
                (wkTysAt w Zero xs)
                (wkRArgsAt w Zero kos)
                (wkEsAt w Zero es)
                conCodes
                lc
                (lawStepsWk laws w wo st)
                (monoInterpFieldsK laws d w g wo mono es ifs)
monoMuDataK laws _ w _ wo _ (MuNeK ne st) = MuNeK (neWkK laws w ne) (lawStepsWk laws w wo st)

-- | Monotonicity of the fields of a 'MuDataK' constructor.
monoInterpFieldsK ::
    KripkeLaws sig ->
    foreach (d :: Nat) (w :: Wk) (g :: List Entry) ->
    WkOk w g' g ->
    (forall (n :: Nat) (e0 :: Expr). Is n -> AtK sig env n g e0 -> AtK sig env n g' (wkEAt w Zero e0)) ->
    foreach (es :: List Expr) ->
    InterpFieldsK sig env (MuDataK sig rt d env codes) cs g es ->
    InterpFieldsK sig env (MuDataK sig rt d env codes) cs g' (wkEsAt w Zero es)
monoInterpFieldsK laws _ w _ _ _ [] IFNilK = case lawWkEsNil laws w Zero of Refl -> IFNilK
monoInterpFieldsK laws d w g wo mono (e : es) (IFConsK p ps) =
    case lawWkEsCons laws w Zero e es of
        Refl -> IFConsK (monoInterpPosK laws d w g wo mono p) (monoInterpFieldsK laws d w g wo mono es ps)

-- | Monotonicity of one field of a 'MuDataK' constructor.
monoInterpPosK ::
    KripkeLaws sig ->
    foreach (d :: Nat) (w :: Wk) (g :: List Entry) ->
    WkOk w g' g ->
    (forall (n :: Nat) (e0 :: Expr). Is n -> AtK sig env n g e0 -> AtK sig env n g' (wkEAt w Zero e0)) ->
    InterpPosK sig env (MuDataK sig rt d env codes) code g e ->
    InterpPosK sig env (MuDataK sig rt d env codes) code g' (wkEAt w Zero e)
monoInterpPosK _ _ _ _ _ mono (IPBaseK n x) = IPBaseK n (mono n x)
monoInterpPosK laws d w g wo mono (IPSelfK mu) = IPSelfK (monoMuDataK laws d w g wo mono mu)
monoInterpPosK laws _ w g wo _ (IPArrK r) = IPArrK (monoRedArrK laws w g wo r)

{- | Monotonicity of 'Red0K'. The case 'SKCon' calls 'monoMuDataK' with a
callback on the instantiated base skeletons, which are not subterms of the
skeleton.
-}
monoRed0K ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    KripkeLaws sig ->
    foreach (s :: SkelTy) (w :: Wk) (g :: List Entry) ->
    WkOk w g' g ->
    Red0K sig rt s g e ->
    Red0K sig rt s g' (wkEAt w Zero e)
monoRed0K _ _ laws SKMatch w _ wo r = monoReductK laws w wo r
monoRed0K _ _ laws SKMult w _ wo r = monoReductK laws w wo r
monoRed0K _ _ laws (SKPrim _) w _ wo r = monoReductK laws w wo r
monoRed0K _ _ laws (SKArr _ _) w g wo r = monoRedArrK laws w g wo r
monoRed0K _ _ laws (SKBox _) w _ wo r = monoReductK laws w wo r
monoRed0K _ _ laws (SKCoArr _) w _ wo r = monoReductK laws w wo r
monoRed0K _ _ laws (SKCoArrR _) w _ wo r = monoReductK laws w wo r
monoRed0K sig rt laws (SKCon d args) w g wo r =
    monoMuDataK
        laws
        d
        w
        g
        wo
        (\(Is n) x -> monoAtRed0ListK sig rt laws (instOpenSkels args (declBases sig rt d)) n w g wo x)
        r

-- | Monotonicity of one predicate of 'Red0ListK'.
monoAtRed0ListK ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    KripkeLaws sig ->
    foreach (ss :: List SkelTy) (n :: Nat) (w :: Wk) (g :: List Entry) ->
    WkOk w g' g ->
    AtK sig (Red0ListK sig rt ss) n g e ->
    AtK sig (Red0ListK sig rt ss) n g' (wkEAt w Zero e)
monoAtRed0ListK _ _ laws [] _ w _ wo r = monoReductK laws w wo r
monoAtRed0ListK sig rt laws (s : _) Zero w g wo r = monoRed0K sig rt laws s w g wo r
monoAtRed0ListK sig rt laws (_ : ss) (Succ n) w g wo r = monoAtRed0ListK sig rt laws ss n w g wo r

{- | Normal-form evidence for 'Red1K'. The function cases recurse on the
result of the Kripke field at a fresh variable.
-}
reify1K ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    KripkeLaws sig ->
    foreach (t :: Ty) (g :: List Entry) ->
    LogicalWfCtx sig g ->
    Red1K sig rt t g e ->
    NfK sig g e
reify1K sig rt _ t _ _ (R1BaseK r) = NfReductK (escape0K sig rt (skel0 sig rt t) r)
reify1K sig rt laws (TArr _ _ _ a b) g wf (R1ArrK il st ka fn) =
    NfFunK
        il
        st
        ( reify1K
            sig
            rt
            laws
            (wkTyAt (WkStep WkId) Zero b)
            (ETerm a : g)
            (LWCTerm ka wf)
            (fn (WkOkStep (ETerm a) WkOkId) (LWCTerm ka wf) (Is (EVar Zero)) (reflect0K sig rt laws (skel0 sig rt a) (NeVar (Is Zero))))
        )
reify1K sig rt laws (TPi _ _ _ a b) g wf (R1PiK il st ka fn) =
    NfFunK
        il
        st
        ( reify1K
            sig
            rt
            laws
            (instTm (wkTyAt (WkStep WkId) (Succ Zero) b) (EVar Zero))
            (ERet a : g)
            (LWCRet ka wf)
            (fn (WkOkStep (ERet a) WkOkId) (LWCRet ka wf) (Is (EVar Zero)) (reflect0K sig rt laws (skel0 sig rt a) (NeVar (Is Zero))))
        )

{- | Functoriality of 'InterpPosK' in the environment and in @self@. The
recursion is on the 'PosCode'. The recursive call for a 'PCArr' field goes
through 'mapRedArrK'.
-}
mapInterpPosK ::
    (forall (n :: Nat) (g0 :: List Entry) (e0 :: Expr). Is n -> AtK sig env1 n g0 e0 -> AtK sig env2 n g0 e0) ->
    (forall (n :: Nat) (g0 :: List Entry) (e0 :: Expr). Is n -> AtK sig env2 n g0 e0 -> AtK sig env1 n g0 e0) ->
    (forall (g0 :: List Entry) (e0 :: Expr). self1 g0 e0 -> self2 g0 e0) ->
    foreach (code :: PosCode) ->
    InterpPosK sig env1 self1 code g e ->
    InterpPosK sig env2 self2 code g e
mapInterpPosK fwd _ _ (PCBase _) (IPBaseK n x) = IPBaseK n (fwd n x)
mapInterpPosK _ _ h PCSelf (IPSelfK x) = IPSelfK (h x)
mapInterpPosK fwd bwd h (PCArr n cod) (IPArrK r) =
    IPArrK (mapRedArrK (\x -> bwd (Is n) x) (\x -> mapInterpPosK fwd bwd h cod x) r)
mapInterpPosK _ _ _ (PCBox _) p = case p of {}
mapInterpPosK _ _ _ (PCCoArr _) p = case p of {}
mapInterpPosK _ _ _ (PCCoArrR _) p = case p of {}

-- | Functoriality of 'InterpFieldsK' (recursion on the codes).
mapInterpFieldsK ::
    (forall (n :: Nat) (g0 :: List Entry) (e0 :: Expr). Is n -> AtK sig env1 n g0 e0 -> AtK sig env2 n g0 e0) ->
    (forall (n :: Nat) (g0 :: List Entry) (e0 :: Expr). Is n -> AtK sig env2 n g0 e0 -> AtK sig env1 n g0 e0) ->
    (forall (g0 :: List Entry) (e0 :: Expr). self1 g0 e0 -> self2 g0 e0) ->
    foreach (codes :: List PosCode) ->
    InterpFieldsK sig env1 self1 codes g es ->
    InterpFieldsK sig env2 self2 codes g es
mapInterpFieldsK _ _ _ [] IFNilK = IFNilK
mapInterpFieldsK fwd bwd h (c : cs) (IFConsK p ps) =
    IFConsK (mapInterpPosK fwd bwd h c p) (mapInterpFieldsK fwd bwd h cs ps)
