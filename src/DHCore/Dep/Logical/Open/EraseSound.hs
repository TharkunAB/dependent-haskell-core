{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Erasure soundness at first-order types: a closed logical term and its
type erasure give the same first-order observation. See Note [Erasure
soundness].
-}
module DHCore.Dep.Logical.Open.EraseSound (
    Obs (..),
    eqObs,
    SObs (..),
    SObsList (..),
    RObs (..),
    RObsList (..),
    Observed (..),
    ObservedList (..),
    FirstOrder (..),
    FOCons (..),
    FOPosList (..),
    FOPos (..),
    firstOrder,
    neValClosed,
    eraseSoundFO,
    ObservedR (..),
    ObservedListR (..),
    eraseSoundB,
    SomePE (..),
    SomePEList (..),
    eraseProofCasesL,
) where

import DHCore.Dep.Context
import DHCore.Dep.EraseThm (RStepsTo, RTerm (..), eraseSteps, eraseTerm (..), eraseTerms (..))
import DHCore.Dep.EraseThm.RuntimePSubst (psubstRNil)
import DHCore.Dep.Logical.NbE (SubList (..))
import DHCore.Dep.Logical.Neutral (NeVal (..))
import DHCore.Dep.Logical.Open.Canonical (neClosed)
import DHCore.Dep.Logical.Open.EraseRel (InterpFieldsE (..), InterpPosE (..), MuDataE (..), PEList (..), PredEqE (..), ProofErased (..), RelE0, RelE0List, RelMatch (..), RelPrim (..), SrcVal (..), atRelE0List)
import DHCore.Dep.Logical.Open.FundErase (NoResult, fundE)
import DHCore.Dep.Logical.Open.FundEraseAlt (noFieldSlots)
import DHCore.Dep.Logical.Open.FundEraseBase (FundE (..), RelSub (..))
import DHCore.Dep.Logical.Open.Fundamental (fundamentalO)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemSub (..))
import DHCore.Dep.Logical.Open.Steps (ncsToSteps, preserveSteps)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), PosCode (..), SkelTy (..), declBases (..), declCodes (..), instOpenSkels (..), skel0 (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalAltsOk (..), LogicalAltsROk (..), LogicalHasType (..), LogicalLitBranches (..), LogicalSlotsOk (..), LogicalWfCtx (..), logicalToHasType)
import DHCore.Dep.Prim (eqPrimLit)
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat)
import Data.Relation.Rewriting.Dependent (starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void, absurd)
import GHC.List (List)

{- Note [Erasure soundness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~
The model is 'soundness-ℕ' of graded-type-theory (Abel, Danielsson and
Eriksson), module Graded.Erasure.Consequences.Soundness, line 273 (the
form for the empty variable context). Its statement, paraphrased: a closed,
well-resourced term of type ℕ reduces to a numeral, and its erasure reduces
to the same numeral. The proof there uses a binary relation from source
terms to target terms and its fundamental lemma.

The erasure. Here the erasure is 'eraseTerm' ("DHCore.Dep.EraseThm.Step").
It removes types, coercions, casts, package witnesses and size evidence.
Type and coercion abstractions and applications become 0-bit markers, and
a marker beta substitutes 'RAbsurd' (graded's ↯). The consistency erasure
'DHCore.Dep.Erase.eraseE' is a different function (Definition C.47 of the
thesis); it has no evaluator. 'eraseTerm' does not read the termination
mode of a binder: 'ModeL' is a termination mode, not a relevance mode, and
a logical argument can carry data. The evaluator is 'RStep' (weak head,
call by name; a primitive field steps inside a constructor).

The observation. An 'Obs' is a constructor with the observations of its
fields, or a literal. The tag of a constructor is the runtime tag:
@Succ d@ for datatype @d@, and 'Zero' for the built-in matchability
values. 'RObs' observes a runtime term: it reduces to a constructor, then
each field is observed. 'SObs' observes a source term: it reduces to a
constructor, a literal or a matchability value, through cast layers. A
cast is runtime-irrelevant, so the layers are not pushed. graded observes
a numeral with a reduction under @suc@; a field observation is the same
idea. 'CoreWhnfEquiv' of "DHCore.Dep.Superopt.Core" is not enough here: it
compares the whole erased head value with ':~:'.

First-order types. 'FirstOrder' is a predicate on skeletons: a primitive
type, the matchability type, or a datatype whose constructors have only
recursive fields ('PCSelf') and fields of first-order base skeletons
('PCBase'). A skeleton does not show existential, equality and size slots
or the type arguments, and 'eraseTerm' removes all of them, so the
observation is defined there. The multiplicity skeleton is not first-order:
the relation gives no evidence for the factors of 'EMultMul'.

Relation to the fork. The closed mode of 'nativeIndexTypeWith' in the fork
(GHC/Core/Type.hs) accepts vanilla, lifted algebraic types with parameters
of kind 'KType', with no existentials, no equalities, no function fields
and no primitive fields, and it checks the fields of the other types that
it reaches. It also accepts a recursion through another datatype, for
example @data Rose = Node (List Rose)@. 'FirstOrder' is inductive, so that
recursion has no derivation here. But 'checkLogicalSig' rejects such a
signature before 'FirstOrder' applies: a declaration at index @d@ mentions
only earlier declarations, and @d@ itself only directly, in strictly
positive positions (Note [Telescopic declaration bounds and positivity] in
"DHCore.Dep.Logical.Positivity"). On a logical signature, each type that
the closed mode accepts is first-order here ('firstOrder' finds the
derivation if the fuel is at least the depth of the nesting). 'FirstOrder'
also accepts erased slots, primitive fields and the matchability type. So
on the signatures where the statement applies, 'FirstOrder' is the wider
predicate.

The proof ('eraseSoundFO'). 'fundamentalO' at the empty context gives the
open relation at the term. The walk over the relation is structural on the
evidence:

  * 'MuNe' and the other neutral forms do not occur at the empty context
    ('neValClosed').
  * A 'ConValO' gives a reduction to a constructor through cast layers.
    'preserveSteps' gives the type at each layer, and 'eraseSteps' gives
    the runtime reduction. The erasure of a cast is the erasure of its body.
  * 'TyCon' at the constructor gives the type of each field ('SlotsOk').
    The field relation comes from the 'MkMuData' evidence itself, so the
    recursion goes into the fields without a measure.

Level 1 is not covered here, and the call-by-need form of the statement
is not here. The weak-head call-by-need form is
'DHCore.Dep.Logical.Fundamental.logicalNormalizeNeed'.

The conditions of graded (Graded.Erasure.LogicalRelation.Fundamental
.Assumptions, lines 45-61, and the module parameters of Soundness) against
this kernel:

  * The zero of the modality is well-behaved: there are no grades here.
    The sort of an entry fixes what erasure removes. This holds by
    construction.
  * The definitions are well-resourced: 'LogicalSig' and the other
    signature premises.
  * Consistency, if erased matches on the empty type are allowed:
    'EAbsurd' erases to 'RAbsurd'. Its typing ('LTyAbsurd') needs a
    coercion between apart types, and 'DHCore.Dep.Complete.absurdClosed'
    refutes a closed one. 'neClosed' refutes a closed neutral term, so a
    closed term of an empty datatype does not exist.
  * Erased matches only in the empty variable context: 'eraseTerm' keeps
    the scrutinee of each match, so this statement has no erased match.
  * No equality reflection: the kernel is intensional. A proof becomes a
    coercion only through a match that binds it. A funext rule (Slice 15)
    would need a NoFunExt premise or a proof of consistency.
  * Higher quotient constructors are not neutral: the kernel has no
    quotients.
  * The usage judgment @𝟘ᶜ ▸ t@: the typing gives each variable a sort,
    and 'DHCore.Dep.EraseThm.Step.irrelSubst' shows that type and coercion
    variables do not occur at run time.
  * Here only: the result skeleton is first-order, and the level is 'L0'.

Pass C1 (step 13b-5b) also removes the scrutinee of a
match. Its condition: the scrutinee has a 'LogicalHasType' derivation, and
its datatype has exactly one constructor with no field slots. The relation
'ProofErased' ("DHCore.Dep.Logical.Open.EraseRel") describes the erasure
with this pass. It does not hold the condition: the fundamental lemma
checks the condition at the 'LTyCase' node of the typing derivation, and a
failed check (C1Mismatch) gives no result, before any substitution (Note
[Erasure with proof cases]). So the theorem for 'ProofErased'
('eraseSoundB') says: the erasure fails the C1 condition at a case, or the
term has a fixed point ('FixPoint'; 'PEFix' is a leaf), or the source
term and the runtime term give the same observation. Its proof is
the walk of 'eraseSoundFO' over the binary relation that 'fundE' gives at
the empty substitution. The runtime reduction comes from the relation
('MkMuDataE', 'RelPrim', 'RelMatch'), not from 'eraseSteps', because the
runtime term is not 'eraseTerm' of the source term. The pipeline is fail-closed for
each term: it applies the theorem to the output of the pass, uses the
erased runtime term only for a positive result, and keeps the unerased
term for a negative result (C1Mismatch or FixPoint). 'eraseProofCasesL' is the pass
on a derivation: it uses a proof case at each case node where the C1
condition holds, with the slot order that 'fundE' checks. Since step
13b-5b', 'fundE'
gives a result for a 'let' whose bound term is at Level 1 (Note [The
binary fundamental lemma at Level 1] in
"DHCore.Dep.Logical.Open.FundErase"). A lemma that the pass
never gives C1Mismatch would remove that check; it is a later
strengthening. This is the erasure of 'J'
and 'K' in graded (Graded.Erasure.Extraction, lines
136-137), and the fork's @-ferase-total-proofs@ (Note [Erasing proven-total
zero-payload proofs] in GHC/CoreToStg.hs). The fork also requires at least
one coercion field, so that it does not erase @()@ or @Proxy@: a
strictness helper such as @rnf@ can get a partial input. Pass C1 accepts
@()@-like types too. This is sound because the scrutinee is logical, so it
terminates at the only constructor, and that constructor has no fields to
observe.
-}

{- | A first-order observation. See Note [Erasure soundness]. 'Obs' has no
class instances: the derived 'Eq' and 'Show' methods are not total for the
totality checker. 'eqObs' is the total equality.
-}
data Obs = OCon Nat Nat (List Obs) | OLit PrimLit

-- | Structural equality of observations.
eqObs :: Obs -> Obs -> Bool
eqObs (OCon d i os) (OCon d' i' os') = eqNat d d' && eqNat i i' && eqObsList os os'
eqObs (OLit l) (OLit l') = case eqPrimLit l l' of
    Just _ -> True
    Nothing -> False
eqObs _ _ = False

-- | 'eqObs' on lists.
eqObsList :: List Obs -> List Obs -> Bool
eqObsList [] [] = True
eqObsList (o : os) (o' : os') = eqObs o o' && eqObsList os os'
eqObsList _ _ = False

-- | The observation of a closed source term, through cast layers. See Note [Erasure soundness].
type SObs :: Sig -> Expr -> Obs -> Type
data SObs sig e o where
    SObsCon :: StepsTo sig [] e (ECon d j ts ord xs kos es) -> SObsList sig es os -> SObs sig e (OCon (Succ d) j os)
    SObsLit :: StepsTo sig [] e (ELit l) -> SObs sig e (OLit l)
    SObsMatch :: StepsTo sig [] e (EMatch m) -> SObs sig e (OCon Zero (matchFlagTag m) [])
    SObsCast :: StepsTo sig [] e (ECast e0 c0) -> SObs sig e0 o -> SObs sig e o
    SObsCastR :: StepsTo sig [] e (ECastR e0 r0) -> SObs sig e0 o -> SObs sig e o

-- | Pointwise 'SObs' over the fields of a constructor.
type SObsList :: Sig -> List Expr -> List Obs -> Type
data SObsList sig es os where
    SObsNil :: SObsList sig [] []
    SObsCons :: SObs sig e o -> SObsList sig es os -> SObsList sig (e : es) (o : os)

-- | The observation of a runtime term. See Note [Erasure soundness].
type RObs :: RTerm -> Obs -> Type
data RObs r o where
    RObsCon :: RStepsTo r (RCon d i ord rs) -> RObsList rs os -> RObs r (OCon d i os)
    RObsLit :: RStepsTo r (RLit l) -> RObs r (OLit l)

-- | Pointwise 'RObs' over the fields of a runtime constructor.
type RObsList :: List RTerm -> List Obs -> Type
data RObsList rs os where
    RObsNil :: RObsList [] []
    RObsCons :: RObs r o -> RObsList rs os -> RObsList (r : rs) (o : os)

-- | One observation of a source term and of its erasure.
type Observed :: Sig -> Expr -> Type
data Observed sig e where
    Observed :: foreach (o :: Obs) -> SObs sig e o -> RObs (eraseTerm e) o -> Observed sig e

-- | 'Observed' for each field of a constructor.
type ObservedList :: Sig -> List Expr -> Type
data ObservedList sig es where
    ObservedList :: foreach (os :: List Obs) -> SObsList sig es os -> RObsList (eraseTerms es) os -> ObservedList sig es

-- | First-order skeletons. See Note [Erasure soundness].
type FirstOrder :: Sig -> RoleTable -> SkelTy -> Type
data FirstOrder sig rt s where
    FOPrim :: FirstOrder sig rt (SKPrim p)
    FOMatch :: FirstOrder sig rt SKMatch
    FOCon :: Is d -> FOCons sig rt (instOpenSkels args (declBases sig rt d)) (declCodes sig rt d) -> FirstOrder sig rt (SKCon d args)

-- | The first-order condition for each constructor of a datatype.
type FOCons :: Sig -> RoleTable -> List SkelTy -> List (List PosCode) -> Type
data FOCons sig rt ss ccs where
    FOConsNil :: FOCons sig rt ss []
    FOConsCons :: FOPosList sig rt ss cs -> FOCons sig rt ss ccs -> FOCons sig rt ss (cs : ccs)

-- | The first-order condition for each field of a constructor.
type FOPosList :: Sig -> RoleTable -> List SkelTy -> List PosCode -> Type
data FOPosList sig rt ss cs where
    FOPosNil :: FOPosList sig rt ss []
    FOPosCons :: FOPos sig rt ss c -> FOPosList sig rt ss cs -> FOPosList sig rt ss (c : cs)

-- | A recursive field, or a field at a first-order base skeleton.
type FOPos :: Sig -> RoleTable -> List SkelTy -> PosCode -> Type
data FOPos sig rt ss c where
    FOPSelf :: FOPos sig rt ss PCSelf
    FOPBase :: Lookup ss n s -> FirstOrder sig rt s -> FOPos sig rt ss (PCBase n)

-- | The first-order condition of the constructor at a lookup.
foConsAt :: FOCons sig rt ss ccs -> Lookup ccs j cs -> FOPosList sig rt ss cs
foConsAt (FOConsCons fp _) LHere = fp
foConsAt (FOConsCons _ rest) (LThere l) = foConsAt rest l
foConsAt FOConsNil l = case l of {}

{- | Decide 'FirstOrder'. The fuel bounds the depth of nested datatypes; the
answer is 'Nothing' if the fuel ends.
-}
firstOrder :: foreach (sig :: Sig) (rt :: RoleTable) -> Nat -> foreach (s :: SkelTy) -> Maybe (FirstOrder sig rt s)
firstOrder _ _ _ (SKPrim _) = Just FOPrim
firstOrder _ _ _ SKMatch = Just FOMatch
firstOrder sig rt (Succ fuel) (SKCon d args) = case foCons sig rt fuel (instOpenSkels args (declBases sig rt d)) (declCodes sig rt d) of
    Just fc -> Just (FOCon (Is d) fc)
    Nothing -> Nothing
firstOrder _ _ _ _ = Nothing

-- | Decide 'FOCons'.
foCons :: foreach (sig :: Sig) (rt :: RoleTable) -> Nat -> foreach (ss :: List SkelTy) (ccs :: List (List PosCode)) -> Maybe (FOCons sig rt ss ccs)
foCons _ _ _ _ [] = Just FOConsNil
foCons sig rt fuel ss (cs : ccs) = case foPosList sig rt fuel ss cs of
    Just fp -> case foCons sig rt fuel ss ccs of
        Just fr -> Just (FOConsCons fp fr)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide 'FOPosList'.
foPosList :: foreach (sig :: Sig) (rt :: RoleTable) -> Nat -> foreach (ss :: List SkelTy) (cs :: List PosCode) -> Maybe (FOPosList sig rt ss cs)
foPosList _ _ _ _ [] = Just FOPosNil
foPosList sig rt fuel ss (c : cs) = case foPos sig rt fuel ss c of
    Just p -> case foPosList sig rt fuel ss cs of
        Just ps -> Just (FOPosCons p ps)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide 'FOPos'.
foPos :: foreach (sig :: Sig) (rt :: RoleTable) -> Nat -> foreach (ss :: List SkelTy) (c :: PosCode) -> Maybe (FOPos sig rt ss c)
foPos _ _ _ _ PCSelf = Just FOPSelf
foPos sig rt fuel ss (PCBase n) = case lookupAt ss n of
    Just (Found s l) -> case firstOrder sig rt fuel s of
        Just fo -> Just (FOPBase l fo)
        Nothing -> Nothing
    Nothing -> Nothing
foPos _ _ _ _ _ = Nothing

-- | There is no neutral value at the empty context. See Note [Erasure soundness].
neValClosed :: NeVal sig [] e -> Void
neValClosed (NVBase _ ne _) = neClosed ne
neValClosed (NVNom _ _ nv _) = neValClosed nv
neValClosed (NVRep _ _ nv _) = neValClosed nv

-- | The type of each field, from the slots of a constructor.
type FieldTypes :: Sig -> List Expr -> Type
data FieldTypes sig es where
    FTNil :: FieldTypes sig []
    FTCons :: HasType sig [] e a -> FieldTypes sig es -> FieldTypes sig (e : es)

-- | Read the field types from 'SlotsOk'.
slotsTypes :: SlotsOk sig [] slots xs kos es env -> FieldTypes sig es
slotsTypes SlotsNil = FTNil
slotsTypes (SlotsEx _ rest) = slotsTypes rest
slotsTypes (SlotsEq _ rest) = slotsTypes rest
slotsTypes (SlotsEqR _ rest) = slotsTypes rest
slotsTypes (SlotsPrim de rest) = FTCons de (slotsTypes rest)
slotsTypes (SlotsSizeOrd _ rest) = slotsTypes rest
slotsTypes (SlotsField de rest) = FTCons de (slotsTypes rest)

-- | A source reduction to @v@ through cast layers.
type CastPath :: Sig -> Expr -> Expr -> Type
data CastPath sig e v where
    CPSteps :: StepsTo sig [] e v -> CastPath sig e v
    CPCast :: StepsTo sig [] e (ECast e0 c0) -> CastPath sig e0 v -> CastPath sig e v
    CPCastR :: StepsTo sig [] e (ECastR e0 r0) -> CastPath sig e0 v -> CastPath sig e v

-- | The source observation at the end of a cast path.
pathSObs :: CastPath sig e (ECon d j ts ord xs kos es) -> SObsList sig es os -> SObs sig e (OCon (Succ d) j os)
pathSObs (CPSteps st) so = SObsCon st so
pathSObs (CPCast st p) so = SObsCast st (pathSObs p so)
pathSObs (CPCastR st p) so = SObsCastR st (pathSObs p so)

-- | A cast path to @v@, the runtime reduction to the erasure of @v@, and the type of @v@.
type ConReach :: Sig -> Expr -> Expr -> Type
data ConReach sig e v where
    ConReach :: CastPath sig e v -> RStepsTo (eraseTerm e) (eraseTerm v) -> HasType sig [] v t -> ConReach sig e v

-- | A typed body of a cast.
type CastBody :: Sig -> Expr -> Type
data CastBody sig e where
    CastBody :: HasType sig [] e t -> CastBody sig e

-- | The body of a typed nominal cast is typed.
castBody :: HasType sig [] (ECast e co) t -> CastBody sig e
castBody (TyCast de _ _) = CastBody de
castBody (TyCastPrim de _) = CastBody de

-- | The body of a typed representational cast is typed.
castRBody :: HasType sig [] (ECastR e rco) t -> CastBody sig e
castRBody (TyCastR de _ _) = CastBody de
castRBody (TyCastRPrim de _) = CastBody de

-- | Follow the cast layers of a 'ConValO' to its constructor. See Note [Erasure soundness].
conReach ::
    forall t.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (d :: Nat) (e :: Expr) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    HasType sig [] e t ->
    ConValO sig d [] e j ts ord xs kos es ->
    ConReach sig e (ECon d j ts ord xs kos es)
conReach sig ws d e j ts ord xs kos es de (CVBare ncs _) =
    let st = ncsToSteps ncs
     in ConReach (CPSteps st) (eraseSteps sig ws e de st) (preserveSteps sig [] ws e (ECon d j ts ord xs kos es) de st)
conReach sig ws d e j ts ord xs kos es de (CVNom e0 c0 cv0 ncs) =
    let st = ncsToSteps ncs
     in case castBody (preserveSteps sig [] ws e (ECast e0 c0) de st) of
            CastBody de0 -> case conReach sig ws d e0 j ts ord xs kos es de0 cv0 of
                ConReach p rs dv -> ConReach (CPCast st p) (starTrans (eraseSteps sig ws e de st) rs) dv
conReach sig ws d e j ts ord xs kos es de (CVRep e0 r0 cv0 ncs) =
    let st = ncsToSteps ncs
     in case castRBody (preserveSteps sig [] ws e (ECastR e0 r0) de st) of
            CastBody de0 -> case conReach sig ws d e0 j ts ord xs kos es de0 cv0 of
                ConReach p rs dv -> ConReach (CPCastR st p) (starTrans (eraseSteps sig ws e de st) rs) dv

-- | Observe a closed term from its relation at a first-order skeleton. See Note [Erasure soundness].
obsRed0 ::
    forall s t.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    FirstOrder sig rt s ->
    HasType sig [] e t ->
    Red0O sig rt s [] e ->
    Observed sig e
obsRed0 sig _ ws e FOPrim de pv = case pv of
    PVBare (Is l) _ st -> Observed (OLit l) (SObsLit st) (RObsLit (eraseSteps sig ws e de st))
    PVCast (Is l) _ _ st -> Observed (OLit l) (SObsCastR st (SObsLit StarRefl)) (RObsLit (eraseSteps sig ws e de st))
    PVNe nv -> absurd (neValClosed nv)
obsRed0 sig _ ws e FOMatch de mv = case mv of
    MVBare (Is m) st -> Observed (OCon Zero (matchFlagTag m) []) (SObsMatch st) (RObsCon (eraseSteps sig ws e de st) RObsNil)
    MVCast (Is m) _ st -> Observed (OCon Zero (matchFlagTag m) []) (SObsCastR st (SObsMatch StarRefl)) (RObsCon (eraseSteps sig ws e de st) RObsNil)
    MVNe nv -> absurd (neValClosed nv)
obsRed0 sig rt ws e (FOCon (Is d) fc) de md = obsMu sig rt ws d e fc de md

-- | Observe a closed term from its datatype relation. See Note [Erasure soundness].
obsMu ::
    forall ss codes t.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (e :: Expr) ->
    FOCons sig rt ss codes ->
    HasType sig [] e t ->
    MuDataO sig rt d (Red0ListO sig rt ss) codes [] e ->
    Observed sig e
obsMu _ _ _ _ _ _ _ (MuNe nv) = absurd (neValClosed nv)
obsMu sig rt ws d e fc de (MkMuData j ts ord xs kos es _ lcode cv ifields) =
    case conReach sig ws d e j ts ord xs kos es de cv of
        ConReach path rs dcon -> case dcon of
            TyCon _ _ _ slotsOk -> case obsFields sig rt ws d es fc ifields (foConsAt fc lcode) (slotsTypes slotsOk) of
                ObservedList os sobs robs -> Observed (OCon (Succ d) j os) (pathSObs path sobs) (RObsCon rs robs)

-- | Observe each field of a constructor. See Note [Erasure soundness].
obsFields ::
    forall ss codes cs.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (es :: List Expr) ->
    FOCons sig rt ss codes ->
    InterpFieldsO sig (Red0ListO sig rt ss) (MuDataO sig rt d (Red0ListO sig rt ss) codes) cs [] es ->
    FOPosList sig rt ss cs ->
    FieldTypes sig es ->
    ObservedList sig es
obsFields _ _ _ _ [] _ IFNil _ _ = ObservedList [] SObsNil RObsNil
obsFields sig rt ws d (e : es) fc (IFCons ip ifs) (FOPosCons fp fps) (FTCons de dts) =
    case obsPos sig rt ws d e fc fp de ip of
        Observed o so ro -> case obsFields sig rt ws d es fc ifs fps dts of
            ObservedList os sos ros -> ObservedList (o : os) (SObsCons so sos) (RObsCons ro ros)

-- | Observe one field of a constructor. See Note [Erasure soundness].
obsPos ::
    forall ss codes c t.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (e :: Expr) ->
    FOCons sig rt ss codes ->
    FOPos sig rt ss c ->
    HasType sig [] e t ->
    InterpPosO sig (Red0ListO sig rt ss) (MuDataO sig rt d (Red0ListO sig rt ss) codes) c [] e ->
    Observed sig e
obsPos sig rt ws d e fc FOPSelf de (IPSelf md) = obsMu sig rt ws d e fc de md
obsPos sig rt ws _ e _ (FOPBase l fo) de (IPBase _ r) = case atRed0List @sig @rt l of
    PredRefl -> obsRed0 sig rt ws e fo de r

{- | Erasure soundness at first-order types (after 'soundness-ℕ' of
graded-type-theory): a closed logical term at a first-order type and its
erasure give the same observation. See Note [Erasure soundness].
-}
eraseSoundFO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (e :: Expr) (a :: Ty) ->
    FirstOrder sig rt (skel0 sig rt a) ->
    LogicalHasType sig [] L0 e a ->
    Observed sig e
eraseSoundFO sig rt ws ls lr e a fo de =
    obsRed0 sig rt ws e fo (logicalToHasType sig de) (fundamentalO sig rt ws ls lr [] [] SLNil L0 e a (worldId LWCNil NTVNil NCNil) SSNil de)

-- | The observations of a closed term and of a runtime term agree. See Note [Erasure soundness].
type ObservedR :: Sig -> Expr -> RTerm -> Type
data ObservedR sig e r where
    ObservedR :: foreach (o :: Obs) -> SObs sig e o -> RObs r o -> ObservedR sig e r

-- | 'ObservedR' across the fields of a constructor.
type ObservedListR :: Sig -> List Expr -> List RTerm -> Type
data ObservedListR sig es rs where
    ObservedListR :: foreach (os :: List Obs) -> SObsList sig es os -> RObsList rs os -> ObservedListR sig es rs

-- | Observe a closed term and a runtime term from their binary relation, as 'obsRed0'. See Note [Erasure soundness].
obsRelE0 ::
    forall s t r.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    FirstOrder sig rt s ->
    HasType sig [] e t ->
    RelE0 sig rt s e r ->
    ObservedR sig e r
obsRelE0 _ _ _ _ FOPrim _ rel = case rel of
    RelPrim (Is l) _ (SVBare st) rst -> ObservedR (OLit l) (SObsLit st) (RObsLit rst)
    RelPrim (Is l) _ (SVCast _ st) rst -> ObservedR (OLit l) (SObsCastR st (SObsLit StarRefl)) (RObsLit rst)
obsRelE0 _ _ _ _ FOMatch _ rel = case rel of
    RelMatch (Is m) (SVBare st) rst -> ObservedR (OCon Zero (matchFlagTag m) []) (SObsMatch st) (RObsCon rst RObsNil)
    RelMatch (Is m) (SVCast _ st) rst -> ObservedR (OCon Zero (matchFlagTag m) []) (SObsCastR st (SObsMatch StarRefl)) (RObsCon rst RObsNil)
obsRelE0 sig rt ws e (FOCon (Is d) fc) de rel = obsMuE sig rt ws d e fc de rel

-- | Observe from the binary datatype relation, as 'obsMu'. See Note [Erasure soundness].
obsMuE ::
    forall ss codes t r.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (e :: Expr) ->
    FOCons sig rt ss codes ->
    HasType sig [] e t ->
    MuDataE sig rt d (RelE0List sig rt ss) codes e r ->
    ObservedR sig e r
obsMuE sig rt ws d e fc de (MkMuDataE j ts ord xs kos es _ _ lcode cv rst _ ifields) =
    case conReach sig ws d e j ts ord xs kos es de cv of
        ConReach path _ dcon -> case dcon of
            TyCon _ _ _ slotsOk -> case obsFieldsE sig rt ws d es fc ifields (foConsAt fc lcode) (slotsTypes slotsOk) of
                ObservedListR os sobs robs -> ObservedR (OCon (Succ d) j os) (pathSObs path sobs) (RObsCon rst robs)

-- | Observe each field from the binary relation, as 'obsFields'. See Note [Erasure soundness].
obsFieldsE ::
    forall ss codes cs rs.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (es :: List Expr) ->
    FOCons sig rt ss codes ->
    InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) cs es rs ->
    FOPosList sig rt ss cs ->
    FieldTypes sig es ->
    ObservedListR sig es rs
obsFieldsE _ _ _ _ [] _ IFNilE _ _ = ObservedListR [] SObsNil RObsNil
obsFieldsE sig rt ws d (e : es) fc (IFConsE ip ifs) (FOPosCons fp fps) (FTCons de dts) =
    case obsPosE sig rt ws d e fc fp de ip of
        ObservedR o so ro -> case obsFieldsE sig rt ws d es fc ifs fps dts of
            ObservedListR os sos ros -> ObservedListR (o : os) (SObsCons so sos) (RObsCons ro ros)

-- | Observe one field from the binary relation, as 'obsPos'. See Note [Erasure soundness].
obsPosE ::
    forall ss codes c t r.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (e :: Expr) ->
    FOCons sig rt ss codes ->
    FOPos sig rt ss c ->
    HasType sig [] e t ->
    InterpPosE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) c e r ->
    ObservedR sig e r
obsPosE sig rt ws d e fc FOPSelf de (IPSelfE md) = obsMuE sig rt ws d e fc de md
obsPosE sig rt ws _ e _ (FOPBase l fo) de (IPBaseE _ rel) = case atRelE0List @sig @rt l of
    PredReflE -> obsRelE0 sig rt ws e fo de rel

{- | Erasure soundness for an erasure with proof cases ('ProofErased'), at
first-order types: 'fundE' gives no result ('NoResult'), or the closed
logical term and the runtime term give the same observation. See Note
[Erasure soundness].
-}
eraseSoundB ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (e :: Expr) (a :: Ty) (r :: RTerm) ->
    FirstOrder sig rt (skel0 sig rt a) ->
    LogicalHasType sig [] L0 e a ->
    ProofErased sig e r ->
    Either NoResult (ObservedR sig e r)
eraseSoundB sig rt ws ls lr e a r fo de pe = case fundE sig rt ws ls lr [] e a r de pe of
    Left nr -> Left nr
    Right (FundE f) -> case psubstRNil Zero r of
        Refl -> Right (obsRelE0 sig rt ws e fo (logicalToHasType sig de) (f SLNil [] RSubNil))

--------------------------------------------------------------------------------
-- Pass C1 on a derivation
--------------------------------------------------------------------------------

-- | A 'ProofErased' witness of a term, with its runtime term hidden.
type SomePE :: Sig -> Expr -> Type
data SomePE sig e where
    SomePE :: ProofErased sig e r -> SomePE sig e

-- | A 'PEList' witness of a list of terms, with its runtime terms hidden.
type SomePEList :: Sig -> List Expr -> Type
data SomePEList sig es where
    SomePEList :: PEList sig es rs -> SomePEList sig es

{- | Pass C1 on a logical derivation. At an 'LTyCase' node with one
alternative, if the declaration has one constructor and its slots have no
field ('noFieldSlots'), the result is 'PECaseProof' with the slot order of
that constructor. This is the condition that 'fundE' checks at the node.
Each other node gives the 'peErase' constructor. See Note [Erasure
soundness].
-}
eraseProofCasesL :: foreach (sig :: Sig) -> LogicalHasType sig g lvl e a -> SomePE sig e
eraseProofCasesL _ (LTyVar _ _) = SomePE PEVar
eraseProofCasesL _ (LTyVarR _ _) = SomePE PEVar
eraseProofCasesL _ (LTyVarTR _ _) = SomePE PEVar
eraseProofCasesL _ LTyMatch = SomePE PEMatch
eraseProofCasesL _ LTyMultOne = SomePE PEMultOne
eraseProofCasesL _ LTyMultMany = SomePE PEMultMany
eraseProofCasesL sig (LTyMultMul dp dq) = case eraseProofCasesL sig dp of
    SomePE pp -> case eraseProofCasesL sig dq of
        SomePE pq -> SomePE (PEMultMul pp pq)
eraseProofCasesL _ LTyLit = SomePE PELit
eraseProofCasesL sig (LTyLam _ _ de _) = case eraseProofCasesL sig de of
    SomePE pb -> SomePE (PELam pb)
eraseProofCasesL sig (LTyLamR _ _ _ de) = case eraseProofCasesL sig de of
    SomePE pb -> SomePE (PELamR pb)
eraseProofCasesL sig (LTyApp df de) = case eraseProofCasesL sig df of
    SomePE pf -> case eraseProofCasesL sig de of
        SomePE pu -> SomePE (PEApp pf pu)
eraseProofCasesL sig (LTyAppR df de) = case eraseProofCasesL sig df of
    SomePE pf -> case eraseProofCasesL sig de of
        SomePE pu -> SomePE (PEApp pf pu)
eraseProofCasesL sig (LTyTLamIdx _ _ de) = case eraseProofCasesL sig de of
    SomePE pb -> SomePE (PETLam pb)
eraseProofCasesL sig (LTyTAppIdx de _) = case eraseProofCasesL sig de of
    SomePE pf -> SomePE (PETApp pf)
eraseProofCasesL sig (LTyTLamType _ de) = case eraseProofCasesL sig de of
    SomePE pb -> SomePE (PETLam pb)
eraseProofCasesL sig (LTyTAppType de _) = case eraseProofCasesL sig de of
    SomePE pf -> SomePE (PETApp pf)
eraseProofCasesL sig (LTyCoLam _ _ _ de) = case eraseProofCasesL sig de of
    SomePE pb -> SomePE (PECoLam pb)
eraseProofCasesL sig (LTyCoLamR _ _ _ de) = case eraseProofCasesL sig de of
    SomePE pb -> SomePE (PECoLamR pb)
eraseProofCasesL sig (LTyCoApp de _) = case eraseProofCasesL sig de of
    SomePE pf -> SomePE (PECoApp pf)
eraseProofCasesL sig (LTyCoAppR de _) = case eraseProofCasesL sig de of
    SomePE pf -> SomePE (PECoAppR pf)
eraseProofCasesL sig (LTyCastPrim de _) = case eraseProofCasesL sig de of
    SomePE pe -> SomePE (PECast pe)
eraseProofCasesL sig (LTyCast de _ _) = case eraseProofCasesL sig de of
    SomePE pe -> SomePE (PECast pe)
eraseProofCasesL sig (LTyCastRPrim de _) = case eraseProofCasesL sig de of
    SomePE pe -> SomePE (PECastR pe)
eraseProofCasesL sig (LTyCastR de _ _) = case eraseProofCasesL sig de of
    SomePE pe -> SomePE (PECastR pe)
eraseProofCasesL sig (LTyCon _ _ _ dslots) = case eraseSlotsL sig dslots of
    SomePEList pes -> SomePE (PECon pes)
eraseProofCasesL sig (LTyCaseMatch de _ dm du) = case eraseProofCasesL sig de of
    SomePE pe -> case eraseProofCasesL sig dm of
        SomePE pm -> case eraseProofCasesL sig du of
            SomePE pu -> SomePE (PECaseMatch pe pm pu)
eraseProofCasesL sig (LTyCaseLit de _ _ dlits ddef) = case eraseProofCasesL sig de of
    SomePE pe -> case eraseLitsL sig dlits of
        SomePEList parms -> case eraseProofCasesL sig ddef of
            SomePE pdef -> SomePE (PECaseLit pe parms pdef)
eraseProofCasesL sig (LTyCase _ de ld _ _ dalts) = case eraseProofCasesL sig de of
    SomePE pe -> case dalts of
        LAltsNil -> SomePE (PECase pe PENil)
        LAltsCons _ da LAltsNil -> case eraseProofCasesL sig da of
            SomePE pa -> case lookupVal sig ld of
                Is (MkDecl _ [MkCon slots]) -> case noFieldSlots slots of
                    Just _ -> SomePE (PECaseProof (slotOrder slots) pe pa)
                    Nothing -> SomePE (PECase pe (PECons pa PENil))
        LAltsCons _ da rest@(LAltsCons _ _ _) -> case eraseProofCasesL sig da of
            SomePE pa -> case eraseAltsL sig rest of
                SomePEList pas -> SomePE (PECase pe (PECons pa pas))
eraseProofCasesL sig (LTyCaseR _ de _ _ _ _ _ dalts) = case eraseProofCasesL sig de of
    SomePE pe -> case eraseAltsRL sig dalts of
        SomePEList pas -> SomePE (PECaseR pe pas)
eraseProofCasesL sig (LTyLet _ _ de db _ _) = case eraseProofCasesL sig de of
    SomePE pe -> case eraseProofCasesL sig db of
        SomePE pb -> SomePE (PELet pe pb)
eraseProofCasesL _ (LTyAbsurd _ _ _) = SomePE PEAbsurd
eraseProofCasesL _ (LTyFixNat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = SomePE PEFix
eraseProofCasesL _ (LTyFixNatR{}) = SomePE PEFix
eraseProofCasesL _ (LTyFixData{}) = SomePE PEFix
eraseProofCasesL sig (LTy0To1 d0) = eraseProofCasesL sig d0

-- | 'eraseProofCasesL' on the fields of 'LTyCon'.
eraseSlotsL :: foreach (sig :: Sig) -> LogicalSlotsOk sig g slots xs kos es env -> SomePEList sig es
eraseSlotsL _ LSlotsNil = SomePEList PENil
eraseSlotsL sig (LSlotsExIdx _ rest) = eraseSlotsL sig rest
eraseSlotsL sig (LSlotsEq _ rest) = eraseSlotsL sig rest
eraseSlotsL sig (LSlotsEqR _ rest) = eraseSlotsL sig rest
eraseSlotsL sig (LSlotsPrim de rest) = case eraseProofCasesL sig de of
    SomePE pe -> case eraseSlotsL sig rest of
        SomePEList pes -> SomePEList (PECons pe pes)
eraseSlotsL sig (LSlotsField de rest) = case eraseProofCasesL sig de of
    SomePE pe -> case eraseSlotsL sig rest of
        SomePEList pes -> SomePEList (PECons pe pes)

-- | 'eraseProofCasesL' on the arms of 'LTyCaseLit'.
eraseLitsL :: foreach (sig :: Sig) -> LogicalLitBranches sig g lvl ks es t -> SomePEList sig es
eraseLitsL _ LLBNil = SomePEList PENil
eraseLitsL sig (LLBCons de rest) = case eraseProofCasesL sig de of
    SomePE pe -> case eraseLitsL sig rest of
        SomePEList pes -> SomePEList (PECons pe pes)

-- | 'eraseProofCasesL' on the alternatives of 'LTyCase'.
eraseAltsL :: foreach (sig :: Sig) -> LogicalAltsOk sig g q alts cs ts r -> SomePEList sig alts
eraseAltsL _ LAltsNil = SomePEList PENil
eraseAltsL sig (LAltsCons _ de rest) = case eraseProofCasesL sig de of
    SomePE pe -> case eraseAltsL sig rest of
        SomePEList pes -> SomePEList (PECons pe pes)

-- | 'eraseProofCasesL' on the alternatives of 'LTyCaseR'.
eraseAltsRL :: foreach (sig :: Sig) -> LogicalAltsROk sig g q alts cs ts i d j r -> SomePEList sig alts
eraseAltsRL _ LAltsRNil = SomePEList PENil
eraseAltsRL sig (LAltsRCons _ _ de rest) = case eraseProofCasesL sig de of
    SomePE pe -> case eraseAltsRL sig rest of
        SomePEList pes -> SomePEList (PECons pe pes)
