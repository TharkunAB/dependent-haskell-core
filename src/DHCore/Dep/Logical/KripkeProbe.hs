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

See Note [Kripke totality probe].
-}
module DHCore.Dep.Logical.KripkeProbe (
    -- * Laws that are not proved yet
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
    mapInterpMuK (..),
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

The laws of weakening are not proved yet (Slice 13b-1). Each function that
needs one takes the record 'KripkeLaws'. The record fields have the planned
signatures. The module has no TRUSTED or TERMINATING pragma.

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
non-positive datatype. Each function is total, except 'mapInterpMuK':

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
  * 'mapInterpMuK' is unknown ("recursion does not decrease"). It passes
    itself as the @self@ callback, and 'mapInterpPosK' applies the callback
    under the lambda of 'mapRedArrK'. Two obstacles are present, and each
    one alone gives the unknown verdict. First, the field of 'RedArrK'
    returns the parameter @pb@, so the result of the field is not a
    structural subterm. Second, the checker does not track a callback
    that a map applies under a lambda. The repro
    "repros/KripkeHoDescentNotTracked.hs" shows each obstacle alone
    ('walkA', 'idMuC'), and a total form without both ('idMuC2',
    'idPosC2').

With these shapes, no function can re-enter 'MuDataK' at 'IPSelfK' below
an 'IPArrK' by recursion on the value. Monotonicity does not need this,
because the monotonicity of a function predicate is a composition of
weakenings.
-}

{- | The laws of weakening that the probe uses. They are not proved yet.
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

{- | Change the environment of a 'MuDataK' with callbacks in both
directions. The @self@ callback is 'mapInterpMuK' itself, so the
recursion re-enters 'MuDataK' at 'IPSelfK', also under 'IPArrK'.
-}
mapInterpMuK ::
    (forall (n :: Nat) (g0 :: List Entry) (e0 :: Expr). Is n -> AtK sig env1 n g0 e0 -> AtK sig env2 n g0 e0) ->
    (forall (n :: Nat) (g0 :: List Entry) (e0 :: Expr). Is n -> AtK sig env2 n g0 e0 -> AtK sig env1 n g0 e0) ->
    MuDataK sig rt d env1 codes g e ->
    MuDataK sig rt d env2 codes g e
mapInterpMuK fwd bwd (MkMuDataK j ts ord xs kos es conCodes lc st ifs) =
    MkMuDataK j ts ord xs kos es conCodes lc st (mapInterpFieldsK fwd bwd (\x -> mapInterpMuK fwd bwd x) conCodes ifs)
mapInterpMuK _ _ (MuNeK ne st) = MuNeK ne st
