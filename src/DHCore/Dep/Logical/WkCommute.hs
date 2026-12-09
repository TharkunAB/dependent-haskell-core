{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Commutation of the weakening action of "DHCore.Dep.Logical.Wk" with the
constructors of the syntax (Slice 13b-3).

See Note [Commuting weakenings with the syntax].
-}
module DHCore.Dep.Logical.WkCommute (
    -- * Types
    wkTyAtVar,
    wkTyAtMatchability,
    wkTyAtMultiplicity,
    wkTyAtPrim,
    wkTyAtArr,
    wkTyAtPi,
    wkTyAtAll,
    wkTyAtCoArr,
    wkTyAtCoArrR,
    wkTyAtTm,

    -- * Kinds
    wkKindAtType,
    wkKindAtUnboxed,
    wkKindAtTy,
    wkKindAtFun,
    wkKindAtCoFun,

    -- * Context entries
    wkEntryAtType,
    wkEntryAtTerm,
    wkEntryAtRet,
    wkEntryAtCoer,
    wkEntryAtCoerR,
    wkEntryAtTypeR,
    wkEntryAtSizeOrd,
    wkEntryAtSizeSub,

    -- * Expressions
    wkEAtVar,
    wkEAtMatch,
    wkEAtMultOne,
    wkEAtMultMany,
    wkEAtMultMul,
    wkEAtLit,
    wkEAtLam,
    wkEAtLamR,
    wkEAtApp,
    wkEAtTLam,
    wkEAtTApp,
    wkEAtCoLam,
    wkEAtCoLamR,
    wkEAtCoApp,
    wkEAtCoAppR,
    wkEAtCast,
    wkEAtCastR,
    wkEAtCon,
    wkEAtCaseMatch,
    wkEAtCaseLit,
    wkEAtCase,
    wkEAtCaseR,
    wkEAtLet,
    wkEAtAbsurd,

    -- * Lists
    wkTysAtNil,
    wkTysAtCons,
    wkEsAtNil,
    wkEsAtCons,
    wkRArgsAtNil,
    wkRArgsAtConsNom,
    wkRArgsAtConsRep,
    wkRArgsAtConsPhant,
) where

import DHCore.Dep.Logical.Wk (
    Wk (..),
    wkCoAt (..),
    wkEAt (..),
    wkEntryAt (..),
    wkEsAt (..),
    wkKindAt (..),
    wkRArgsAt (..),
    wkRCoAt (..),
    wkTyAt (..),
    wkTysAt (..),
    wkVarAt (..),
 )
import DHCore.Dep.Prim (PrimLit, PrimTy, UnliftedRep)
import DHCore.Dep.Syntax (
    Co,
    Expr (..),
    Kind (..),
    MatchFlag,
    RArg (..),
    RCo,
    RetVis,
    SlotTag,
    TermMode,
    Ty (..),
 )
import DHCore.Dep.Typing (Entry (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Commuting weakenings with the syntax]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The action of a weakening is a sequence of shifts at a cutoff (see
Note [Weakenings as one type] in "DHCore.Dep.Logical.Wk", decision 1). Thus
@wkTyAt w c (TArr tm mf q a b)@ does not reduce while @w@ is not known. This
module gives one lemma for each constructor in the list of Slice 13b-3 (see
"Coverage" below). Each lemma moves the action into the fields:

  wkTyAtArr :: forall c tm mf q a b. foreach (w :: Wk) ->
      wkTyAt w c (TArr tm mf q a b)
          :~: TArr tm (wkTyAt w c mf) (wkTyAt w c q) (wkTyAt w c a) (wkTyAt w c b)

Each proof is an induction on @w@ with three clauses:

  * 'WkId': both sides are equal by definition ('Refl').
  * 'WkStep' @w@: the induction hypothesis at the same cutoff. Then the
    clause of the shift function for the constructor gives the right side
    ('Refl').
  * 'WkLift' @w@: the induction hypothesis at @Succ c@. Both sides reduce
    to the induction hypothesis.

The cutoff of each field is the cutoff that the shift function uses for
that field: @c@ for a field outside a binder, and @Succ c@ for a field
under one binder (for example the body of 'ELam', 'TAll' and 'KFun', and the
branches of 'ECaseLit'). None of the forms in this module binds two
variables. In the 'WkStep' case, @shiftTy (Succ c) (wkTyAt w (Succ c) b)@ is
@wkTyAt (WkStep w) (Succ c) b@ by definition, so a field under a binder
needs no other lemma.

The lemmas take the weakening as a retained argument, because the proof
inspects it. The cutoff and the fields are erased. A caller gives them by
type application, so that a caller that has the syntax only in its types
can use the lemmas.

The list actions iterate the list shifts (see the Note in
"DHCore.Dep.Logical.Wk"). The list lemmas are for nil and cons. There is
no action on one 'RArg', so the cons lemmas for 'wkRArgsAt' are for each
form of the head that has an action on its fields: 'RANom', 'RARep' and
'RAPhant'. 'RASizeOrd' and 'RASizeSub' have no action on their evidence,
and the logical fragment does not use them.

Coverage. The 'Expr' lemmas cover the 24 forms in the conclusions of the
32 rules of 'LogicalHasType'. The 'Ty' lemmas cover the forms that the
rules of 'LogicalKind' and 'LogicalHasType' use, with one exception:
'tConApp', in 'LogicalKind' and in the result type of 'LTyCon'. Its lemma
is in the substitution part of Slice 13b-3, because it needs lemmas for
'TCon' and 'TApp' and an induction on the arguments. 'TTm' occurs in the
matchability field of the result type of 'LTyLam', 'LTyTLamIdx' and
'LTyTLamType'. The module also covers all forms of 'Kind' and 'Entry', and
nil and cons of the list sorts.
-}

-- | 'wkTyAt' commutes with 'TVar'. 'wkVarAt' weakens the variable.
wkTyAtVar ::
    forall (c :: Nat) (x :: Nat).
    foreach (w :: Wk) ->
    wkTyAt w c (TVar x) :~: TVar (wkVarAt w c x)
wkTyAtVar WkId = Refl
wkTyAtVar (WkStep w) = case wkTyAtVar @c @x w of Refl -> Refl
wkTyAtVar (WkLift w) = wkTyAtVar @(Succ c) @x w

-- | 'wkTyAt' commutes with 'TMatchability'.
wkTyAtMatchability ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkTyAt w c TMatchability :~: TMatchability
wkTyAtMatchability WkId = Refl
wkTyAtMatchability (WkStep w) = case wkTyAtMatchability @c w of Refl -> Refl
wkTyAtMatchability (WkLift w) = wkTyAtMatchability @(Succ c) w

-- | 'wkTyAt' commutes with 'TMultiplicity'.
wkTyAtMultiplicity ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkTyAt w c TMultiplicity :~: TMultiplicity
wkTyAtMultiplicity WkId = Refl
wkTyAtMultiplicity (WkStep w) = case wkTyAtMultiplicity @c w of Refl -> Refl
wkTyAtMultiplicity (WkLift w) = wkTyAtMultiplicity @(Succ c) w

-- | 'wkTyAt' commutes with 'TPrim'.
wkTyAtPrim ::
    forall (c :: Nat) (p :: PrimTy).
    foreach (w :: Wk) ->
    wkTyAt w c (TPrim p) :~: TPrim p
wkTyAtPrim WkId = Refl
wkTyAtPrim (WkStep w) = case wkTyAtPrim @c @p w of Refl -> Refl
wkTyAtPrim (WkLift w) = wkTyAtPrim @(Succ c) @p w

-- | 'wkTyAt' commutes with 'TArr'.
wkTyAtArr ::
    forall (c :: Nat) (tm :: TermMode) (mf :: Ty) (q :: Ty) (a :: Ty) (b :: Ty).
    foreach (w :: Wk) ->
    wkTyAt w c (TArr tm mf q a b) :~: TArr tm (wkTyAt w c mf) (wkTyAt w c q) (wkTyAt w c a) (wkTyAt w c b)
wkTyAtArr WkId = Refl
wkTyAtArr (WkStep w) = case wkTyAtArr @c @tm @mf @q @a @b w of Refl -> Refl
wkTyAtArr (WkLift w) = wkTyAtArr @(Succ c) @tm @mf @q @a @b w

-- | 'wkTyAt' commutes with 'TPi'. The codomain is under one binder.
wkTyAtPi ::
    forall (c :: Nat) (tm :: TermMode) (vis :: RetVis) (q :: Ty) (a :: Ty) (b :: Ty).
    foreach (w :: Wk) ->
    wkTyAt w c (TPi tm vis q a b) :~: TPi tm vis (wkTyAt w c q) (wkTyAt w c a) (wkTyAt w (Succ c) b)
wkTyAtPi WkId = Refl
wkTyAtPi (WkStep w) = case wkTyAtPi @c @tm @vis @q @a @b w of Refl -> Refl
wkTyAtPi (WkLift w) = wkTyAtPi @(Succ c) @tm @vis @q @a @b w

-- | 'wkTyAt' commutes with 'TAll'. The body is under one binder.
wkTyAtAll ::
    forall (c :: Nat) (tm :: TermMode) (mf :: Ty) (k :: Kind) (b :: Ty).
    foreach (w :: Wk) ->
    wkTyAt w c (TAll tm mf k b) :~: TAll tm (wkTyAt w c mf) (wkKindAt w c k) (wkTyAt w (Succ c) b)
wkTyAtAll WkId = Refl
wkTyAtAll (WkStep w) = case wkTyAtAll @c @tm @mf @k @b w of Refl -> Refl
wkTyAtAll (WkLift w) = wkTyAtAll @(Succ c) @tm @mf @k @b w

-- | 'wkTyAt' commutes with 'TCoArr'. The body is under one binder.
wkTyAtCoArr ::
    forall (c :: Nat) (t1 :: Ty) (t2 :: Ty) (b :: Ty).
    foreach (w :: Wk) ->
    wkTyAt w c (TCoArr t1 t2 b) :~: TCoArr (wkTyAt w c t1) (wkTyAt w c t2) (wkTyAt w (Succ c) b)
wkTyAtCoArr WkId = Refl
wkTyAtCoArr (WkStep w) = case wkTyAtCoArr @c @t1 @t2 @b w of Refl -> Refl
wkTyAtCoArr (WkLift w) = wkTyAtCoArr @(Succ c) @t1 @t2 @b w

-- | 'wkTyAt' commutes with 'TCoArrR'. The body is under one binder.
wkTyAtCoArrR ::
    forall (c :: Nat) (t1 :: Ty) (t2 :: Ty) (b :: Ty).
    foreach (w :: Wk) ->
    wkTyAt w c (TCoArrR t1 t2 b) :~: TCoArrR (wkTyAt w c t1) (wkTyAt w c t2) (wkTyAt w (Succ c) b)
wkTyAtCoArrR WkId = Refl
wkTyAtCoArrR (WkStep w) = case wkTyAtCoArrR @c @t1 @t2 @b w of Refl -> Refl
wkTyAtCoArrR (WkLift w) = wkTyAtCoArrR @(Succ c) @t1 @t2 @b w

-- | 'wkTyAt' commutes with 'TTm'.
wkTyAtTm ::
    forall (c :: Nat) (e :: Expr).
    foreach (w :: Wk) ->
    wkTyAt w c (TTm e) :~: TTm (wkEAt w c e)
wkTyAtTm WkId = Refl
wkTyAtTm (WkStep w) = case wkTyAtTm @c @e w of Refl -> Refl
wkTyAtTm (WkLift w) = wkTyAtTm @(Succ c) @e w

-- | 'wkKindAt' commutes with 'KType'.
wkKindAtType ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkKindAt w c KType :~: KType
wkKindAtType WkId = Refl
wkKindAtType (WkStep w) = case wkKindAtType @c w of Refl -> Refl
wkKindAtType (WkLift w) = wkKindAtType @(Succ c) w

-- | 'wkKindAt' commutes with 'KUnboxed'.
wkKindAtUnboxed ::
    forall (c :: Nat) (rep :: UnliftedRep).
    foreach (w :: Wk) ->
    wkKindAt w c (KUnboxed rep) :~: KUnboxed rep
wkKindAtUnboxed WkId = Refl
wkKindAtUnboxed (WkStep w) = case wkKindAtUnboxed @c @rep w of Refl -> Refl
wkKindAtUnboxed (WkLift w) = wkKindAtUnboxed @(Succ c) @rep w

-- | 'wkKindAt' commutes with 'KTy'.
wkKindAtTy ::
    forall (c :: Nat) (a :: Ty).
    foreach (w :: Wk) ->
    wkKindAt w c (KTy a) :~: KTy (wkTyAt w c a)
wkKindAtTy WkId = Refl
wkKindAtTy (WkStep w) = case wkKindAtTy @c @a w of Refl -> Refl
wkKindAtTy (WkLift w) = wkKindAtTy @(Succ c) @a w

-- | 'wkKindAt' commutes with 'KFun'. The result kind is under one binder.
wkKindAtFun ::
    forall (c :: Nat) (m :: Ty) (k1 :: Kind) (k2 :: Kind).
    foreach (w :: Wk) ->
    wkKindAt w c (KFun m k1 k2) :~: KFun (wkTyAt w c m) (wkKindAt w c k1) (wkKindAt w (Succ c) k2)
wkKindAtFun WkId = Refl
wkKindAtFun (WkStep w) = case wkKindAtFun @c @m @k1 @k2 w of Refl -> Refl
wkKindAtFun (WkLift w) = wkKindAtFun @(Succ c) @m @k1 @k2 w

-- | 'wkKindAt' commutes with 'KCoFun'. The result kind is under one binder.
wkKindAtCoFun ::
    forall (c :: Nat) (t1 :: Ty) (t2 :: Ty) (k :: Kind).
    foreach (w :: Wk) ->
    wkKindAt w c (KCoFun t1 t2 k) :~: KCoFun (wkTyAt w c t1) (wkTyAt w c t2) (wkKindAt w (Succ c) k)
wkKindAtCoFun WkId = Refl
wkKindAtCoFun (WkStep w) = case wkKindAtCoFun @c @t1 @t2 @k w of Refl -> Refl
wkKindAtCoFun (WkLift w) = wkKindAtCoFun @(Succ c) @t1 @t2 @k w

-- | 'wkEntryAt' commutes with 'EType'.
wkEntryAtType ::
    forall (c :: Nat) (k :: Kind).
    foreach (w :: Wk) ->
    wkEntryAt w c (EType k) :~: EType (wkKindAt w c k)
wkEntryAtType WkId = Refl
wkEntryAtType (WkStep w) = case wkEntryAtType @c @k w of Refl -> Refl
wkEntryAtType (WkLift w) = wkEntryAtType @(Succ c) @k w

-- | 'wkEntryAt' commutes with 'ETerm'.
wkEntryAtTerm ::
    forall (c :: Nat) (a :: Ty).
    foreach (w :: Wk) ->
    wkEntryAt w c (ETerm a) :~: ETerm (wkTyAt w c a)
wkEntryAtTerm WkId = Refl
wkEntryAtTerm (WkStep w) = case wkEntryAtTerm @c @a w of Refl -> Refl
wkEntryAtTerm (WkLift w) = wkEntryAtTerm @(Succ c) @a w

-- | 'wkEntryAt' commutes with 'ERet'.
wkEntryAtRet ::
    forall (c :: Nat) (a :: Ty).
    foreach (w :: Wk) ->
    wkEntryAt w c (ERet a) :~: ERet (wkTyAt w c a)
wkEntryAtRet WkId = Refl
wkEntryAtRet (WkStep w) = case wkEntryAtRet @c @a w of Refl -> Refl
wkEntryAtRet (WkLift w) = wkEntryAtRet @(Succ c) @a w

-- | 'wkEntryAt' commutes with 'ECoer'.
wkEntryAtCoer ::
    forall (c :: Nat) (t1 :: Ty) (t2 :: Ty).
    foreach (w :: Wk) ->
    wkEntryAt w c (ECoer t1 t2) :~: ECoer (wkTyAt w c t1) (wkTyAt w c t2)
wkEntryAtCoer WkId = Refl
wkEntryAtCoer (WkStep w) = case wkEntryAtCoer @c @t1 @t2 w of Refl -> Refl
wkEntryAtCoer (WkLift w) = wkEntryAtCoer @(Succ c) @t1 @t2 w

-- | 'wkEntryAt' commutes with 'ECoerR'.
wkEntryAtCoerR ::
    forall (c :: Nat) (t1 :: Ty) (t2 :: Ty).
    foreach (w :: Wk) ->
    wkEntryAt w c (ECoerR t1 t2) :~: ECoerR (wkTyAt w c t1) (wkTyAt w c t2)
wkEntryAtCoerR WkId = Refl
wkEntryAtCoerR (WkStep w) = case wkEntryAtCoerR @c @t1 @t2 w of Refl -> Refl
wkEntryAtCoerR (WkLift w) = wkEntryAtCoerR @(Succ c) @t1 @t2 w

-- | 'wkEntryAt' commutes with 'ETypeR'.
wkEntryAtTypeR ::
    forall (c :: Nat) (a :: Ty).
    foreach (w :: Wk) ->
    wkEntryAt w c (ETypeR a) :~: ETypeR (wkTyAt w c a)
wkEntryAtTypeR WkId = Refl
wkEntryAtTypeR (WkStep w) = case wkEntryAtTypeR @c @a w of Refl -> Refl
wkEntryAtTypeR (WkLift w) = wkEntryAtTypeR @(Succ c) @a w

-- | 'wkEntryAt' commutes with 'ESizeOrd'.
wkEntryAtSizeOrd ::
    forall (c :: Nat) (p :: Ty).
    foreach (w :: Wk) ->
    wkEntryAt w c (ESizeOrd p) :~: ESizeOrd (wkTyAt w c p)
wkEntryAtSizeOrd WkId = Refl
wkEntryAtSizeOrd (WkStep w) = case wkEntryAtSizeOrd @c @p w of Refl -> Refl
wkEntryAtSizeOrd (WkLift w) = wkEntryAtSizeOrd @(Succ c) @p w

-- | 'wkEntryAt' commutes with 'ESizeSub'.
wkEntryAtSizeSub ::
    forall (c :: Nat) (a :: Ty) (b :: Ty).
    foreach (w :: Wk) ->
    wkEntryAt w c (ESizeSub a b) :~: ESizeSub (wkTyAt w c a) (wkTyAt w c b)
wkEntryAtSizeSub WkId = Refl
wkEntryAtSizeSub (WkStep w) = case wkEntryAtSizeSub @c @a @b w of Refl -> Refl
wkEntryAtSizeSub (WkLift w) = wkEntryAtSizeSub @(Succ c) @a @b w

-- | 'wkEAt' commutes with 'EVar'. 'wkVarAt' weakens the variable.
wkEAtVar ::
    forall (c :: Nat) (x :: Nat).
    foreach (w :: Wk) ->
    wkEAt w c (EVar x) :~: EVar (wkVarAt w c x)
wkEAtVar WkId = Refl
wkEAtVar (WkStep w) = case wkEAtVar @c @x w of Refl -> Refl
wkEAtVar (WkLift w) = wkEAtVar @(Succ c) @x w

-- | 'wkEAt' commutes with 'EMatch'.
wkEAtMatch ::
    forall (c :: Nat) (m :: MatchFlag).
    foreach (w :: Wk) ->
    wkEAt w c (EMatch m) :~: EMatch m
wkEAtMatch WkId = Refl
wkEAtMatch (WkStep w) = case wkEAtMatch @c @m w of Refl -> Refl
wkEAtMatch (WkLift w) = wkEAtMatch @(Succ c) @m w

-- | 'wkEAt' commutes with 'EMultOne'.
wkEAtMultOne ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkEAt w c EMultOne :~: EMultOne
wkEAtMultOne WkId = Refl
wkEAtMultOne (WkStep w) = case wkEAtMultOne @c w of Refl -> Refl
wkEAtMultOne (WkLift w) = wkEAtMultOne @(Succ c) w

-- | 'wkEAt' commutes with 'EMultMany'.
wkEAtMultMany ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkEAt w c EMultMany :~: EMultMany
wkEAtMultMany WkId = Refl
wkEAtMultMany (WkStep w) = case wkEAtMultMany @c w of Refl -> Refl
wkEAtMultMany (WkLift w) = wkEAtMultMany @(Succ c) w

-- | 'wkEAt' commutes with 'EMultMul'.
wkEAtMultMul ::
    forall (c :: Nat) (p :: Expr) (q :: Expr).
    foreach (w :: Wk) ->
    wkEAt w c (EMultMul p q) :~: EMultMul (wkEAt w c p) (wkEAt w c q)
wkEAtMultMul WkId = Refl
wkEAtMultMul (WkStep w) = case wkEAtMultMul @c @p @q w of Refl -> Refl
wkEAtMultMul (WkLift w) = wkEAtMultMul @(Succ c) @p @q w

-- | 'wkEAt' commutes with 'ELit'.
wkEAtLit ::
    forall (c :: Nat) (l :: PrimLit).
    foreach (w :: Wk) ->
    wkEAt w c (ELit l) :~: ELit l
wkEAtLit WkId = Refl
wkEAtLit (WkStep w) = case wkEAtLit @c @l w of Refl -> Refl
wkEAtLit (WkLift w) = wkEAtLit @(Succ c) @l w

-- | 'wkEAt' commutes with 'ELam'. The body is under one binder.
wkEAtLam ::
    forall (c :: Nat) (tm :: TermMode) (q :: Ty) (a :: Ty) (b :: Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ELam tm q a b) :~: ELam tm (wkTyAt w c q) (wkTyAt w c a) (wkEAt w (Succ c) b)
wkEAtLam WkId = Refl
wkEAtLam (WkStep w) = case wkEAtLam @c @tm @q @a @b w of Refl -> Refl
wkEAtLam (WkLift w) = wkEAtLam @(Succ c) @tm @q @a @b w

-- | 'wkEAt' commutes with 'ELamR'. The body is under one binder.
wkEAtLamR ::
    forall (c :: Nat) (tm :: TermMode) (vis :: RetVis) (q :: Ty) (a :: Ty) (b :: Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ELamR tm vis q a b) :~: ELamR tm vis (wkTyAt w c q) (wkTyAt w c a) (wkEAt w (Succ c) b)
wkEAtLamR WkId = Refl
wkEAtLamR (WkStep w) = case wkEAtLamR @c @tm @vis @q @a @b w of Refl -> Refl
wkEAtLamR (WkLift w) = wkEAtLamR @(Succ c) @tm @vis @q @a @b w

-- | 'wkEAt' commutes with 'EApp'.
wkEAtApp ::
    forall (c :: Nat) (f :: Expr) (a :: Expr).
    foreach (w :: Wk) ->
    wkEAt w c (EApp f a) :~: EApp (wkEAt w c f) (wkEAt w c a)
wkEAtApp WkId = Refl
wkEAtApp (WkStep w) = case wkEAtApp @c @f @a w of Refl -> Refl
wkEAtApp (WkLift w) = wkEAtApp @(Succ c) @f @a w

-- | 'wkEAt' commutes with 'ETLam'. The body is under one binder.
wkEAtTLam ::
    forall (c :: Nat) (tm :: TermMode) (k :: Kind) (b :: Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ETLam tm k b) :~: ETLam tm (wkKindAt w c k) (wkEAt w (Succ c) b)
wkEAtTLam WkId = Refl
wkEAtTLam (WkStep w) = case wkEAtTLam @c @tm @k @b w of Refl -> Refl
wkEAtTLam (WkLift w) = wkEAtTLam @(Succ c) @tm @k @b w

-- | 'wkEAt' commutes with 'ETApp'.
wkEAtTApp ::
    forall (c :: Nat) (e :: Expr) (t :: Ty).
    foreach (w :: Wk) ->
    wkEAt w c (ETApp e t) :~: ETApp (wkEAt w c e) (wkTyAt w c t)
wkEAtTApp WkId = Refl
wkEAtTApp (WkStep w) = case wkEAtTApp @c @e @t w of Refl -> Refl
wkEAtTApp (WkLift w) = wkEAtTApp @(Succ c) @e @t w

-- | 'wkEAt' commutes with 'ECoLam'. The body is under one binder.
wkEAtCoLam ::
    forall (c :: Nat) (t1 :: Ty) (t2 :: Ty) (b :: Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ECoLam t1 t2 b) :~: ECoLam (wkTyAt w c t1) (wkTyAt w c t2) (wkEAt w (Succ c) b)
wkEAtCoLam WkId = Refl
wkEAtCoLam (WkStep w) = case wkEAtCoLam @c @t1 @t2 @b w of Refl -> Refl
wkEAtCoLam (WkLift w) = wkEAtCoLam @(Succ c) @t1 @t2 @b w

-- | 'wkEAt' commutes with 'ECoLamR'. The body is under one binder.
wkEAtCoLamR ::
    forall (c :: Nat) (t1 :: Ty) (t2 :: Ty) (b :: Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ECoLamR t1 t2 b) :~: ECoLamR (wkTyAt w c t1) (wkTyAt w c t2) (wkEAt w (Succ c) b)
wkEAtCoLamR WkId = Refl
wkEAtCoLamR (WkStep w) = case wkEAtCoLamR @c @t1 @t2 @b w of Refl -> Refl
wkEAtCoLamR (WkLift w) = wkEAtCoLamR @(Succ c) @t1 @t2 @b w

-- | 'wkEAt' commutes with 'ECoApp'.
wkEAtCoApp ::
    forall (c :: Nat) (e :: Expr) (k :: Co).
    foreach (w :: Wk) ->
    wkEAt w c (ECoApp e k) :~: ECoApp (wkEAt w c e) (wkCoAt w c k)
wkEAtCoApp WkId = Refl
wkEAtCoApp (WkStep w) = case wkEAtCoApp @c @e @k w of Refl -> Refl
wkEAtCoApp (WkLift w) = wkEAtCoApp @(Succ c) @e @k w

-- | 'wkEAt' commutes with 'ECoAppR'.
wkEAtCoAppR ::
    forall (c :: Nat) (e :: Expr) (k :: RCo).
    foreach (w :: Wk) ->
    wkEAt w c (ECoAppR e k) :~: ECoAppR (wkEAt w c e) (wkRCoAt w c k)
wkEAtCoAppR WkId = Refl
wkEAtCoAppR (WkStep w) = case wkEAtCoAppR @c @e @k w of Refl -> Refl
wkEAtCoAppR (WkLift w) = wkEAtCoAppR @(Succ c) @e @k w

-- | 'wkEAt' commutes with 'ECast'.
wkEAtCast ::
    forall (c :: Nat) (e :: Expr) (k :: Co).
    foreach (w :: Wk) ->
    wkEAt w c (ECast e k) :~: ECast (wkEAt w c e) (wkCoAt w c k)
wkEAtCast WkId = Refl
wkEAtCast (WkStep w) = case wkEAtCast @c @e @k w of Refl -> Refl
wkEAtCast (WkLift w) = wkEAtCast @(Succ c) @e @k w

-- | 'wkEAt' commutes with 'ECastR'.
wkEAtCastR ::
    forall (c :: Nat) (e :: Expr) (r :: RCo).
    foreach (w :: Wk) ->
    wkEAt w c (ECastR e r) :~: ECastR (wkEAt w c e) (wkRCoAt w c r)
wkEAtCastR WkId = Refl
wkEAtCastR (WkStep w) = case wkEAtCastR @c @e @r w of Refl -> Refl
wkEAtCastR (WkLift w) = wkEAtCastR @(Succ c) @e @r w

-- | 'wkEAt' commutes with 'ECon'.
wkEAtCon ::
    forall (c :: Nat) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ECon d i ts ord xs kos es) :~: ECon d i (wkTysAt w c ts) ord (wkTysAt w c xs) (wkRArgsAt w c kos) (wkEsAt w c es)
wkEAtCon WkId = Refl
wkEAtCon (WkStep w) = case wkEAtCon @c @d @i @ts @ord @xs @kos @es w of Refl -> Refl
wkEAtCon (WkLift w) = wkEAtCon @(Succ c) @d @i @ts @ord @xs @kos @es w

-- | 'wkEAt' commutes with 'ECaseMatch'.
wkEAtCaseMatch ::
    forall (c :: Nat) (e :: Expr) (r :: Ty) (m :: Expr) (u :: Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ECaseMatch e r m u) :~: ECaseMatch (wkEAt w c e) (wkTyAt w c r) (wkEAt w c m) (wkEAt w c u)
wkEAtCaseMatch WkId = Refl
wkEAtCaseMatch (WkStep w) = case wkEAtCaseMatch @c @e @r @m @u w of Refl -> Refl
wkEAtCaseMatch (WkLift w) = wkEAtCaseMatch @(Succ c) @e @r @m @u w

-- | 'wkEAt' commutes with 'ECaseLit'. The branches are under one binder.
wkEAtCaseLit ::
    forall (c :: Nat) (e :: Expr) (r :: Ty) (keys :: List PrimLit) (alts :: List Expr) (def :: Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ECaseLit e r keys alts def) :~: ECaseLit (wkEAt w c e) (wkTyAt w c r) keys (wkEsAt w (Succ c) alts) (wkEAt w (Succ c) def)
wkEAtCaseLit WkId = Refl
wkEAtCaseLit (WkStep w) = case wkEAtCaseLit @c @e @r @keys @alts @def w of Refl -> Refl
wkEAtCaseLit (WkLift w) = wkEAtCaseLit @(Succ c) @e @r @keys @alts @def w

-- | 'wkEAt' commutes with 'ECase'.
wkEAtCase ::
    forall (c :: Nat) (q :: Ty) (e :: Expr) (r :: Ty) (alts :: List Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ECase q e r alts) :~: ECase (wkTyAt w c q) (wkEAt w c e) (wkTyAt w c r) (wkEsAt w c alts)
wkEAtCase WkId = Refl
wkEAtCase (WkStep w) = case wkEAtCase @c @q @e @r @alts w of Refl -> Refl
wkEAtCase (WkLift w) = wkEAtCase @(Succ c) @q @e @r @alts w

-- | 'wkEAt' commutes with 'ECaseR'.
wkEAtCaseR ::
    forall (c :: Nat) (q :: Ty) (i :: Ty) (e :: Expr) (k :: Co) (r :: Ty) (alts :: List Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ECaseR q i e k r alts) :~: ECaseR (wkTyAt w c q) (wkTyAt w c i) (wkEAt w c e) (wkCoAt w c k) (wkTyAt w c r) (wkEsAt w c alts)
wkEAtCaseR WkId = Refl
wkEAtCaseR (WkStep w) = case wkEAtCaseR @c @q @i @e @k @r @alts w of Refl -> Refl
wkEAtCaseR (WkLift w) = wkEAtCaseR @(Succ c) @q @i @e @k @r @alts w

-- | 'wkEAt' commutes with 'ELet'. The body is under one binder.
wkEAtLet ::
    forall (c :: Nat) (q :: Ty) (a :: Ty) (e :: Expr) (b :: Expr).
    foreach (w :: Wk) ->
    wkEAt w c (ELet q a e b) :~: ELet (wkTyAt w c q) (wkTyAt w c a) (wkEAt w c e) (wkEAt w (Succ c) b)
wkEAtLet WkId = Refl
wkEAtLet (WkStep w) = case wkEAtLet @c @q @a @e @b w of Refl -> Refl
wkEAtLet (WkLift w) = wkEAtLet @(Succ c) @q @a @e @b w

-- | 'wkEAt' commutes with 'EAbsurd'.
wkEAtAbsurd ::
    forall (c :: Nat) (r :: Ty) (k :: Co).
    foreach (w :: Wk) ->
    wkEAt w c (EAbsurd r k) :~: EAbsurd (wkTyAt w c r) (wkCoAt w c k)
wkEAtAbsurd WkId = Refl
wkEAtAbsurd (WkStep w) = case wkEAtAbsurd @c @r @k w of Refl -> Refl
wkEAtAbsurd (WkLift w) = wkEAtAbsurd @(Succ c) @r @k w

-- | 'wkTysAt' keeps the empty list.
wkTysAtNil ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkTysAt w c [] :~: []
wkTysAtNil WkId = Refl
wkTysAtNil (WkStep w) = case wkTysAtNil @c w of Refl -> Refl
wkTysAtNil (WkLift w) = wkTysAtNil @(Succ c) w

-- | 'wkTysAt' commutes with cons.
wkTysAtCons ::
    forall (c :: Nat) (t :: Ty) (ts :: List Ty).
    foreach (w :: Wk) ->
    wkTysAt w c (t : ts) :~: (wkTyAt w c t : wkTysAt w c ts)
wkTysAtCons WkId = Refl
wkTysAtCons (WkStep w) = case wkTysAtCons @c @t @ts w of Refl -> Refl
wkTysAtCons (WkLift w) = wkTysAtCons @(Succ c) @t @ts w

-- | 'wkEsAt' keeps the empty list.
wkEsAtNil ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkEsAt w c [] :~: []
wkEsAtNil WkId = Refl
wkEsAtNil (WkStep w) = case wkEsAtNil @c w of Refl -> Refl
wkEsAtNil (WkLift w) = wkEsAtNil @(Succ c) w

-- | 'wkEsAt' commutes with cons.
wkEsAtCons ::
    forall (c :: Nat) (e :: Expr) (es :: List Expr).
    foreach (w :: Wk) ->
    wkEsAt w c (e : es) :~: (wkEAt w c e : wkEsAt w c es)
wkEsAtCons WkId = Refl
wkEsAtCons (WkStep w) = case wkEsAtCons @c @e @es w of Refl -> Refl
wkEsAtCons (WkLift w) = wkEsAtCons @(Succ c) @e @es w

-- | 'wkRArgsAt' keeps the empty list.
wkRArgsAtNil ::
    forall (c :: Nat).
    foreach (w :: Wk) ->
    wkRArgsAt w c [] :~: []
wkRArgsAtNil WkId = Refl
wkRArgsAtNil (WkStep w) = case wkRArgsAtNil @c w of Refl -> Refl
wkRArgsAtNil (WkLift w) = wkRArgsAtNil @(Succ c) w

-- | 'wkRArgsAt' commutes with cons of a 'RANom' argument.
wkRArgsAtConsNom ::
    forall (c :: Nat) (k :: Co) (kos :: List RArg).
    foreach (w :: Wk) ->
    wkRArgsAt w c (RANom k : kos) :~: (RANom (wkCoAt w c k) : wkRArgsAt w c kos)
wkRArgsAtConsNom WkId = Refl
wkRArgsAtConsNom (WkStep w) = case wkRArgsAtConsNom @c @k @kos w of Refl -> Refl
wkRArgsAtConsNom (WkLift w) = wkRArgsAtConsNom @(Succ c) @k @kos w

-- | 'wkRArgsAt' commutes with cons of a 'RARep' argument.
wkRArgsAtConsRep ::
    forall (c :: Nat) (r :: RCo) (kos :: List RArg).
    foreach (w :: Wk) ->
    wkRArgsAt w c (RARep r : kos) :~: (RARep (wkRCoAt w c r) : wkRArgsAt w c kos)
wkRArgsAtConsRep WkId = Refl
wkRArgsAtConsRep (WkStep w) = case wkRArgsAtConsRep @c @r @kos w of Refl -> Refl
wkRArgsAtConsRep (WkLift w) = wkRArgsAtConsRep @(Succ c) @r @kos w

-- | 'wkRArgsAt' commutes with cons of a 'RAPhant' argument.
wkRArgsAtConsPhant ::
    forall (c :: Nat) (t1 :: Ty) (t2 :: Ty) (kos :: List RArg).
    foreach (w :: Wk) ->
    wkRArgsAt w c (RAPhant t1 t2 : kos) :~: (RAPhant (wkTyAt w c t1) (wkTyAt w c t2) : wkRArgsAt w c kos)
wkRArgsAtConsPhant WkId = Refl
wkRArgsAtConsPhant (WkStep w) = case wkRArgsAtConsPhant @c @t1 @t2 @kos w of Refl -> Refl
wkRArgsAtConsPhant (WkLift w) = wkRArgsAtConsPhant @(Succ c) @t1 @t2 @kos w
