{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure syntactic inversion, unshifting, lookup strengthening, and step
strengthening lemmas backing Appendix C Lemma C.11 ("DHCore.Dep.AppendixC.Strengthen")
and Lemma C.20 ("DHCore.Dep.AppendixC.Determinacy").
-}
module DHCore.Dep.AppendixC.Strengthen.Syntax (
    DummyCoArg,
    DummyExpr,
    DummyRepl,
    dummyCoArg (..),
    dummyExpr (..),
    dummyRepl (..),
    shiftKindInj (..),
    shiftTyInj (..),
    shiftTysInj (..),
    shiftCoInj (..),
    shiftRCoInj (..),
    shiftRArgInj (..),
    shiftSubMultCoInj (..),
    shiftEInj (..),
    shiftEsInj (..),
    shiftUInj (..),
    shiftUsInj (..),
    shiftSubstFreshK (..),
    shiftSubstFreshTy (..),
    shiftSubstFreshTys (..),
    shiftSubstFreshCo (..),
    shiftSubstFreshRCo (..),
    shiftSubstFreshRArg (..),
    shiftSubstFreshSubMultCo (..),
    shiftSubstFreshE (..),
    shiftSubstFreshEs (..),
    freshZeroUnshift (..),
    ShiftOneSwap (..),
    shiftOneSwap (..),
    ShiftTwoSwap (..),
    shiftTwoSwap (..),
    LookupStr (..),
    lookupStrengthen (..),
    LookupShiftTyInv (..),
    lookupShiftTyInv (..),
    LookupShiftEInv (..),
    lookupShiftEInv (..),
    ShiftConSpineInv (..),
    shiftTConSpineInv (..),
    shiftTConSpineCastInv (..),
    InstSlotAtShiftInv (..),
    instSlotAtShiftInv (..),
    typeRetKindUnshift (..),
    sameHigherKindUnshift (..),
    rigidHeadUnshift (..),
    tyHeadUnshift (..),
    apartStrengthen (..),
    FunViewUnshift (..),
    funViewUnshift (..),
    selectedStrengthen (..),
    lamValueUnshift (..),
    readyUnshift (..),
    sameKindTagUnshift (..),
    unshiftE (..),
    unshiftTy (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Insert (..), Is (..), Is2 (..), entryAt, isConSpineVal, shiftShiftEntry)
import DHCore.Dep.Family.Equation (FamilyRule)
import DHCore.Dep.Family.Select (SelectedAt)
import DHCore.Dep.Fresh (
    FreshCo,
    FreshE,
    FreshEs,
    FreshK,
    FreshRArg,
    FreshRCo,
    FreshRepl (..),
    FreshSubMultCo,
    FreshTy,
    FreshTys,
    adjacentShiftCo,
    adjacentShiftE,
    adjacentShiftEs,
    adjacentShiftK,
    adjacentShiftRArg,
    adjacentShiftRCo,
    adjacentShiftSubMultCo,
    adjacentShiftTy,
    adjacentShiftTys,
    fCoCoRefl,
    fEETy,
    fRArgRANom,
    freshDummy,
    freshShiftedTy,
    freshSubstTy,
 )
import DHCore.Dep.Lemmas (
    shiftShiftTy,
    shiftSubstCo,
    shiftSubstE,
    shiftSubstEs,
    shiftSubstK,
    shiftSubstRArg,
    shiftSubstRCo,
    shiftSubstSubMultCo,
    shiftSubstTy,
    shiftSubstTys,
    substShiftCo,
    substShiftE,
    substShiftEs,
    substShiftK,
    substShiftRArg,
    substShiftRArgs,
    substShiftRCo,
    substShiftSubMultCo,
    substShiftTy,
    substShiftTys,
 )
import DHCore.Dep.Par (substSelected)
import DHCore.Dep.Retained (FunView (..))
import DHCore.Dep.Sig (Slot, instSlotAt (..))
import DHCore.Dep.Step (LamValue, SameKindTag, substSameKindTag)
import DHCore.Dep.StepLemmas (
    lamSubst,
    readySubst,
    shiftInstSlotAt,
    shiftTConSpine,
    substInstSlotAt,
    substTConSpine,
    substTConSpineCast,
 )
import DHCore.Dep.StrictFields (FieldsReady)
import DHCore.Dep.Syntax (
    Co (..),
    ConSpine (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Repl (..),
    SizeSort (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    cohEvidence (..),
    shiftCo (..),
    shiftE (..),
    shiftEs (..),
    shiftKind (..),
    shiftRArg (..),
    shiftRArgs (..),
    shiftRCo (..),
    shiftRepl (..),
    shiftSubMultCo (..),
    shiftTy (..),
    shiftTys (..),
    substCo (..),
    substE (..),
    substEs (..),
    substKind (..),
    substRArg (..),
    substRArgs (..),
    substRCo (..),
    substSubMultCo (..),
    substTy (..),
    substTys (..),
    tConSpine (..),
    tyArgs (..),
    unitBody (..),
 )
import DHCore.Dep.Typing (Apart (..), Entry (..), Lookup (..), LookupEntry (..), RigidHead (..), SameHigherKind (..), TyHead (..), TypeRetKind (..), shiftEntry (..))
import DHCore.Dep.Untyped (U (..), shiftU (..), shiftUs (..), substShiftU, substShiftUs, substU (..), substUs (..))
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (leRefl, ltZeroSucc)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Closed unit type used inside dummy replacements.
type DummyUnit = unitBody

-- | Closed coherent dummy coercion replacement (type level).
type DummyCoArg = RANom (CoRefl DummyUnit)

-- | Closed coherent dummy expression replacement (type level).
type DummyExpr = ETy DummyUnit

-- | Closed coherent dummy simultaneous replacement (type level).
type DummyRepl = 'Repl DummyUnit DummyCoArg DummyExpr

-- | Closed coherent dummy coercion replacement (term level).
dummyCoArg :: RArg
dummyCoArg = RANom (CoRefl unitBody)

-- | Closed coherent dummy expression replacement (term level).
dummyExpr :: Expr
dummyExpr = ETy unitBody

-- | Closed coherent dummy simultaneous replacement (term level).
dummyRepl :: Repl
dummyRepl = cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)

-- | 'DummyRepl' is fresh at every index.
freshDummyRepl :: FreshRepl x DummyRepl
freshDummyRepl = FreshRepl freshDummy (fRArgRANom (fCoCoRefl freshDummy)) (fEETy freshDummy)

-- | 'shiftKind' at any cutoff is injective.
shiftKindInj :: foreach (c :: Nat) (k1 :: Kind) (k2 :: Kind) -> shiftKind c k1 :~: shiftKind c k2 -> k1 :~: k2
shiftKindInj c k1 k2 eq = case substShiftK c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) k1 of
    Refl -> case substShiftK c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) k2 of
        Refl -> case eq of
            Refl -> Refl

-- | 'shiftTy' at any cutoff is injective.
shiftTyInj :: foreach (c :: Nat) (t1 :: Ty) (t2 :: Ty) -> shiftTy c t1 :~: shiftTy c t2 -> t1 :~: t2
shiftTyInj c t1 t2 eq = case substShiftTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t1 of
    Refl -> case substShiftTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t2 of
        Refl -> case eq of
            Refl -> Refl

-- | 'shiftTys' at any cutoff is injective.
shiftTysInj :: foreach (c :: Nat) (ts1 :: List Ty) (ts2 :: List Ty) -> shiftTys c ts1 :~: shiftTys c ts2 -> ts1 :~: ts2
shiftTysInj c ts1 ts2 eq = case substShiftTys c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) ts1 of
    Refl -> case substShiftTys c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) ts2 of
        Refl -> case eq of
            Refl -> Refl

-- | 'shiftCo' at any cutoff is injective.
shiftCoInj :: foreach (c :: Nat) (co1 :: Co) (co2 :: Co) -> shiftCo c co1 :~: shiftCo c co2 -> co1 :~: co2
shiftCoInj c co1 co2 eq = case substShiftCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) co1 of
    Refl -> case substShiftCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) co2 of
        Refl -> case eq of
            Refl -> Refl

-- | 'shiftRCo' at any cutoff is injective.
shiftRCoInj :: foreach (c :: Nat) (r1 :: RCo) (r2 :: RCo) -> shiftRCo c r1 :~: shiftRCo c r2 -> r1 :~: r2
shiftRCoInj c r1 r2 eq = case substShiftRCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) r1 of
    Refl -> case substShiftRCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) r2 of
        Refl -> case eq of
            Refl -> Refl

-- | 'shiftRArg' at any cutoff is injective.
shiftRArgInj :: foreach (c :: Nat) (a1 :: RArg) (a2 :: RArg) -> shiftRArg c a1 :~: shiftRArg c a2 -> a1 :~: a2
shiftRArgInj c a1 a2 eq = case substShiftRArg c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) a1 of
    Refl -> case substShiftRArg c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) a2 of
        Refl -> case eq of
            Refl -> Refl

-- | 'shiftSubMultCo' at any cutoff is injective.
shiftSubMultCoInj :: foreach (c :: Nat) (s1 :: SubMultCo) (s2 :: SubMultCo) -> shiftSubMultCo c s1 :~: shiftSubMultCo c s2 -> s1 :~: s2
shiftSubMultCoInj c s1 s2 eq = case substShiftSubMultCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) s1 of
    Refl -> case substShiftSubMultCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) s2 of
        Refl -> case eq of
            Refl -> Refl

-- | 'shiftE' at any cutoff is injective.
shiftEInj :: foreach (c :: Nat) (e1 :: Expr) (e2 :: Expr) -> shiftE c e1 :~: shiftE c e2 -> e1 :~: e2
shiftEInj c e1 e2 eq = case substShiftE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e1 of
    Refl -> case substShiftE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e2 of
        Refl -> case eq of
            Refl -> Refl

-- | 'shiftEs' at any cutoff is injective.
shiftEsInj :: foreach (c :: Nat) (es1 :: List Expr) (es2 :: List Expr) -> shiftEs c es1 :~: shiftEs c es2 -> es1 :~: es2
shiftEsInj c es1 es2 eq = case substShiftEs c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) es1 of
    Refl -> case substShiftEs c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) es2 of
        Refl -> case eq of
            Refl -> Refl

-- | 'shiftU' at any cutoff is injective.
shiftUInj :: foreach (c :: Nat) (u1 :: U) (u2 :: U) -> shiftU c u1 :~: shiftU c u2 -> u1 :~: u2
shiftUInj c u1 u2 eq = case substShiftU c (UCon Zero Zero []) u1 of
    Refl -> case substShiftU c (UCon Zero Zero []) u2 of
        Refl -> case eq of
            Refl -> Refl

-- | 'shiftUs' at any cutoff is injective.
shiftUsInj :: foreach (c :: Nat) (us1 :: List U) (us2 :: List U) -> shiftUs c us1 :~: shiftUs c us2 -> us1 :~: us2
shiftUsInj c us1 us2 eq = case substShiftUs c (UCon Zero Zero []) us1 of
    Refl -> case substShiftUs c (UCon Zero Zero []) us2 of
        Refl -> case eq of
            Refl -> Refl

-- | A fresh kind equals the shift of its lowered form.
shiftSubstFreshK ::
    foreach (c :: Nat) (s :: Repl) (k :: Kind) ->
    FreshK c k ->
    shiftKind c (substKind c s k) :~: k
shiftSubstFreshK c s k fr = case shiftSubstK c c (leRefl c) s k of
    Refl -> case adjacentShiftK fr of
        Refl -> substShiftK (Succ c) (shiftRepl c s) k

-- | A fresh type equals the shift of its lowered form.
shiftSubstFreshTy ::
    foreach (c :: Nat) (s :: Repl) (t :: Ty) ->
    FreshTy c t ->
    shiftTy c (substTy c s t) :~: t
shiftSubstFreshTy c s t fr = case shiftSubstTy c c (leRefl c) s t of
    Refl -> case adjacentShiftTy fr of
        Refl -> substShiftTy (Succ c) (shiftRepl c s) t

-- | A fresh list of types equals the shift of its lowered form.
shiftSubstFreshTys ::
    foreach (c :: Nat) (s :: Repl) (ts :: List Ty) ->
    FreshTys c ts ->
    shiftTys c (substTys c s ts) :~: ts
shiftSubstFreshTys c s ts fr = case shiftSubstTys c c (leRefl c) s ts of
    Refl -> case adjacentShiftTys fr of
        Refl -> substShiftTys (Succ c) (shiftRepl c s) ts

-- | A fresh coercion equals the shift of its lowered form.
shiftSubstFreshCo ::
    foreach (c :: Nat) (s :: Repl) (co :: Co) ->
    FreshCo c co ->
    shiftCo c (substCo c s co) :~: co
shiftSubstFreshCo c s co fr = case shiftSubstCo c c (leRefl c) s co of
    Refl -> case adjacentShiftCo fr of
        Refl -> substShiftCo (Succ c) (shiftRepl c s) co

-- | A fresh representational coercion equals the shift of its lowered form.
shiftSubstFreshRCo ::
    foreach (c :: Nat) (s :: Repl) (rco :: RCo) ->
    FreshRCo c rco ->
    shiftRCo c (substRCo c s rco) :~: rco
shiftSubstFreshRCo c s rco fr = case shiftSubstRCo c c (leRefl c) s rco of
    Refl -> case adjacentShiftRCo fr of
        Refl -> substShiftRCo (Succ c) (shiftRepl c s) rco

-- | A fresh role argument equals the shift of its lowered form.
shiftSubstFreshRArg ::
    foreach (c :: Nat) (s :: Repl) (a :: RArg) ->
    FreshRArg c a ->
    shiftRArg c (substRArg c s a) :~: a
shiftSubstFreshRArg c s a fr = case shiftSubstRArg c c (leRefl c) s a of
    Refl -> case adjacentShiftRArg fr of
        Refl -> substShiftRArg (Succ c) (shiftRepl c s) a

-- | A fresh sub-multiplicity coercion equals the shift of its lowered form.
shiftSubstFreshSubMultCo ::
    foreach (c :: Nat) (s :: Repl) (sc :: SubMultCo) ->
    FreshSubMultCo c sc ->
    shiftSubMultCo c (substSubMultCo c s sc) :~: sc
shiftSubstFreshSubMultCo c s sc fr = case shiftSubstSubMultCo c c (leRefl c) s sc of
    Refl -> case adjacentShiftSubMultCo fr of
        Refl -> substShiftSubMultCo (Succ c) (shiftRepl c s) sc

-- | A fresh expression equals the shift of its lowered form.
shiftSubstFreshE ::
    foreach (c :: Nat) (s :: Repl) (e :: Expr) ->
    FreshE c e ->
    shiftE c (substE c s e) :~: e
shiftSubstFreshE c s e fr = case shiftSubstE c c (leRefl c) s e of
    Refl -> case adjacentShiftE fr of
        Refl -> substShiftE (Succ c) (shiftRepl c s) e

-- | A fresh list of expressions equals the shift of its lowered form.
shiftSubstFreshEs ::
    foreach (c :: Nat) (s :: Repl) (es :: List Expr) ->
    FreshEs c es ->
    shiftEs c (substEs c s es) :~: es
shiftSubstFreshEs c s es fr = case shiftSubstEs c c (leRefl c) s es of
    Refl -> case adjacentShiftEs fr of
        Refl -> substShiftEs (Succ c) (shiftRepl c s) es

-- | If @shiftTy (Succ c) t@ is fresh at @Zero@, then @t@ is fresh at @Zero@.
freshZeroUnshift ::
    foreach (c :: Nat) (t :: Ty) ->
    FreshTy Zero (shiftTy (Succ c) t) ->
    FreshTy Zero t
freshZeroUnshift c t fr = case substShiftTy (Succ c) (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t of
    Refl -> freshSubstTy (Succ c) (shiftTy (Succ c) t) ltZeroSucc freshDummyRepl fr

-- | Outcome of peeling one outer @shiftTy Zero@ past @shiftTy (Succ c)@.
type ShiftOneSwap :: Nat -> Ty -> Ty -> Type
data ShiftOneSwap c r b0 where
    ShiftOneSwap ::
        Is r0 ->
        r :~: shiftTy c r0 ->
        b0 :~: shiftTy Zero r0 ->
        ShiftOneSwap c r b0

-- | Helper for 'shiftOneSwap' with a retained lowered candidate @r0@.
shiftOneSwapWith ::
    foreach (c :: Nat) (r :: Ty) (b0 :: Ty) (r0 :: Ty) ->
    shiftTy Zero r0 :~: b0 ->
    shiftTy Zero r :~: shiftTy (Succ c) b0 ->
    ShiftOneSwap c r b0
shiftOneSwapWith c r _ r0 Refl eq = case shiftShiftTy (LEZero :: LE Zero c) r0 of
    Refl -> ShiftOneSwap (Is r0) (shiftTyInj Zero r (shiftTy c r0) eq) Refl

-- | Recover @r0@ when @shiftTy Zero r :~: shiftTy (Succ c) b0@.
shiftOneSwap ::
    foreach (c :: Nat) (r :: Ty) (b0 :: Ty) ->
    shiftTy Zero r :~: shiftTy (Succ c) b0 ->
    ShiftOneSwap c r b0
shiftOneSwap c r b0 eq =
    let fr0 = case eq of
            Refl -> freshZeroUnshift c b0 (freshShiftedTy Zero r)
     in shiftOneSwapWith
            c
            r
            b0
            (substTy Zero (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) b0)
            (shiftSubstFreshTy Zero (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) b0 fr0)
            eq

-- | Outcome of peeling a double outer shift past a shifted type.
type ShiftTwoSwap :: Nat -> Ty -> Ty -> Type
data ShiftTwoSwap c r b0 where
    ShiftTwoSwap ::
        Is r0 ->
        r :~: shiftTy c r0 ->
        b0 :~: shiftTy Zero (shiftTy Zero r0) ->
        ShiftTwoSwap c r b0

-- | Recover @r0@ when @shiftTy Zero (shiftTy Zero r) :~: shiftTy (Succ (Succ c)) b0@.
shiftTwoSwap ::
    foreach (c :: Nat) (r :: Ty) (b0 :: Ty) ->
    shiftTy Zero (shiftTy Zero r) :~: shiftTy (Succ (Succ c)) b0 ->
    ShiftTwoSwap c r b0
shiftTwoSwap c r b0 eq = case shiftOneSwap (Succ c) (shiftTy Zero r) b0 eq of
    ShiftOneSwap (Is b1) eq1 Refl -> case shiftOneSwap c r b1 eq1 of
        ShiftOneSwap (Is r0) eqR Refl -> ShiftTwoSwap (Is r0) eqR Refl

-- | Outcome of strengthening a context lookup past an inserted entry.
type LookupStr :: Nat -> List Entry -> Nat -> Entry -> Type
data LookupStr c g x en where
    LookupStr ::
        Is en0 ->
        en :~: shiftEntry c en0 ->
        LookupEntry g x en0 ->
        LookupStr c g x en

-- | Strengthen a context lookup when the variable index skips the inserted position.
lookupStrengthen ::
    forall h g' en.
    foreach (c :: Nat) (g :: List Entry) (x :: Nat) ->
    Insert c h g g' ->
    LookupEntry g' (shiftVar c x) en ->
    LookupStr c g x en
lookupStrengthen Zero g _ InsZ (EThere l0) = case entryAt g l0 of
    Is en0 -> LookupStr (Is en0) Refl l0
lookupStrengthen (Succ c0) (b : _) Zero (InsS _) EHere =
    case shiftShiftEntry (LEZero :: LE Zero c0) b of
        Refl -> LookupStr (Is (shiftEntry Zero b)) Refl EHere
lookupStrengthen (Succ c0) (_ : g0) (Succ x0) (InsS ins') (EThere l') =
    case lookupStrengthen c0 g0 x0 ins' l' of
        LookupStr (Is en0) Refl l0 -> case shiftShiftEntry (LEZero :: LE Zero c0) en0 of
            Refl -> LookupStr (Is (shiftEntry Zero en0)) Refl (EThere l0)

-- | Outcome of strengthening a 'Lookup' in a shifted list of types.
type LookupShiftTyInv :: Nat -> List Ty -> Nat -> Ty -> Type
data LookupShiftTyInv c ts k t where
    LookupShiftTyInv ::
        Is t0 ->
        t :~: shiftTy c t0 ->
        Lookup ts k t0 ->
        LookupShiftTyInv c ts k t

-- | Invert a 'Lookup' inside @shiftTys c ts@.
lookupShiftTyInv ::
    forall k t.
    foreach (c :: Nat) (ts :: List Ty) ->
    Lookup (shiftTys c ts) k t ->
    LookupShiftTyInv c ts k t
lookupShiftTyInv _ [] l = case l of {}
lookupShiftTyInv _ (t0 : _) LHere = LookupShiftTyInv (Is t0) Refl LHere
lookupShiftTyInv c (_ : ts) (LThere l) = case lookupShiftTyInv c ts l of
    LookupShiftTyInv t0 eq l0 -> LookupShiftTyInv t0 eq (LThere l0)

-- | Outcome of strengthening a 'Lookup' in a shifted list of expressions.
type LookupShiftEInv :: Nat -> List Expr -> Nat -> Expr -> Type
data LookupShiftEInv c es k e where
    LookupShiftEInv ::
        Is e0 ->
        e :~: shiftE c e0 ->
        Lookup es k e0 ->
        LookupShiftEInv c es k e

-- | Invert a 'Lookup' inside @shiftEs c es@.
lookupShiftEInv ::
    forall k e.
    foreach (c :: Nat) (es :: List Expr) ->
    Lookup (shiftEs c es) k e ->
    LookupShiftEInv c es k e
lookupShiftEInv _ [] l = case l of {}
lookupShiftEInv _ (e0 : _) LHere = LookupShiftEInv (Is e0) Refl LHere
lookupShiftEInv c (_ : es) (LThere l) = case lookupShiftEInv c es l of
    LookupShiftEInv e0 eq l0 -> LookupShiftEInv e0 eq (LThere l0)

-- | Recover a retained value from a 'Just' equality.
justVal :: foreach (m :: Maybe a) -> m :~: Just x -> Is x
justVal (Just x) Refl = Is x
justVal Nothing eq = case eq of {}

-- | Outcome of inverting 'tConSpine' on a shifted type.
type ShiftConSpineInv :: Nat -> Ty -> Nat -> List Ty -> Type
data ShiftConSpineInv c u d ts' where
    ShiftConSpineInv ::
        Is ts ->
        ts' :~: shiftTys c ts ->
        tConSpine u :~: IsConSpine d ts ->
        ShiftConSpineInv c u d ts'

-- | Invert @tConSpine (shiftTy c u) :~: IsConSpine d ts'@.
shiftTConSpineInv ::
    forall d ts'.
    foreach (c :: Nat) (u :: Ty) ->
    tConSpine (shiftTy c u) :~: IsConSpine d ts' ->
    ShiftConSpineInv c u d ts'
shiftTConSpineInv c u eq =
    case isConSpineVal (tConSpine (shiftTy c u)) eq of
        Is2 _ ts' -> case substShiftTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) u of
            Refl -> case substTConSpine c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) (shiftTy c u) eq of
                eq0 -> case shiftTConSpine c u eq0 of
                    eq1 -> case eq of
                        Refl -> case eq1 of
                            Refl -> ShiftConSpineInv (Is (substTys c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) ts')) Refl eq0

-- | Invert @tConSpine (shiftTy c u) :~: IsCastSpine@.
shiftTConSpineCastInv ::
    foreach (c :: Nat) (u :: Ty) ->
    tConSpine (shiftTy c u) :~: IsCastSpine ->
    tConSpine u :~: IsCastSpine
shiftTConSpineCastInv c u eq =
    case substShiftTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) u of
        Refl -> substTConSpineCast c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) (shiftTy c u) eq

-- | Outcome of inverting 'instSlotAt' on shifted constructor arguments.
type InstSlotAtShiftInv :: Nat -> List Slot -> Nat -> List Ty -> List Ty -> List RArg -> List Expr -> Ty -> Type
data InstSlotAtShiftInv c slots k env xs kos es t' where
    InstSlotAtShiftInv ::
        Is t0 ->
        t' :~: shiftTy c t0 ->
        instSlotAt slots k (tyArgs env) xs kos es :~: Just t0 ->
        InstSlotAtShiftInv c slots k env xs kos es t'

-- | Invert @instSlotAt@ on shifted constructor arguments.
instSlotAtShiftInv ::
    forall t'.
    foreach (c :: Nat) (slots :: List Slot) (k :: Nat) (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotAt slots k (tyArgs (shiftTys c env)) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just t' ->
    InstSlotAtShiftInv c slots k env xs kos es t'
instSlotAtShiftInv c slots k env xs kos es eq =
    case justVal (instSlotAt slots k (tyArgs (shiftTys c env)) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)) eq of
        Is t' -> case substShiftTys c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) env of
            Refl -> case substShiftTys c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) xs of
                Refl -> case substShiftRArgs c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) kos of
                    Refl -> case substShiftEs c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) es of
                        Refl ->
                            case substInstSlotAt c (RANom (CoRefl unitBody)) (ETy unitBody) Refl slots k (shiftTys c env) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) eq of
                                eq0 -> case shiftInstSlotAt c slots k env xs kos es eq0 of
                                    eq1 -> case eq of
                                        Refl -> case eq1 of
                                            Refl -> InstSlotAtShiftInv (Is (substTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t')) Refl eq0

-- | 'TypeRetKind' strengthens past a shift.
typeRetKindUnshift :: foreach (c :: Nat) (k :: Kind) -> TypeRetKind (shiftKind c k) -> TypeRetKind k
typeRetKindUnshift _ KType TRKType = TRKType
typeRetKindUnshift _ (KFun _ _ _) TRKFun = TRKFun
typeRetKindUnshift _ (KCoFun _ _ _) TRKCoFun = TRKCoFun

-- | 'SameHigherKind' strengthens past a shift.
sameHigherKindUnshift ::
    foreach (c :: Nat) (k1 :: Kind) (k2 :: Kind) ->
    SameHigherKind (shiftKind c k1) (shiftKind c k2) ->
    SameHigherKind k1 k2
sameHigherKindUnshift _ (KFun _ _ _) (KFun _ _ _) SHKFun = SHKFun
sameHigherKindUnshift _ (KCoFun _ _ _) (KCoFun _ _ _) SHKCoFun = SHKCoFun

-- | 'RigidHead' strengthens past a shift.
rigidHeadUnshift :: foreach (c :: Nat) (f :: Ty) -> RigidHead (shiftTy c f) -> RigidHead f
rigidHeadUnshift _ (TCon _) RigidCon = RigidCon
rigidHeadUnshift c (TApp f _) (RigidApp h) = RigidApp (rigidHeadUnshift c f h)

-- | 'TyHead' strengthens past a shift.
tyHeadUnshift :: foreach (c :: Nat) (t :: Ty) -> TyHead (shiftTy c t) h -> TyHead t h
tyHeadUnshift _ (TArr _ _ _ _ _) THArr = THArr
tyHeadUnshift _ (TAll _ _ _ _) THAll = THAll
tyHeadUnshift _ (TPi _ _ _ _ _) THPi = THPi
tyHeadUnshift _ (TCoArr _ _ _) THCoArr = THCoArr
tyHeadUnshift _ (TCoArrR _ _ _) THCoArrR = THCoArrR
tyHeadUnshift _ (TCon _) THCon = THCon
tyHeadUnshift _ (TPro _ _ _ _) THPro = THPro
tyHeadUnshift c (TApp f _) (THApp h) = THApp (rigidHeadUnshift c f h)
tyHeadUnshift _ TMatchability THMatchability = THMatchability
tyHeadUnshift _ TMultiplicity THMultiplicity = THMultiplicity
tyHeadUnshift _ TMultOne THMultOne = THMultOne
tyHeadUnshift _ TMultMany THMultMany = THMultMany
tyHeadUnshift _ (TMultMul _ _) THMultMul = THMultMul
tyHeadUnshift _ (TPrim _) THPrim = THPrim
tyHeadUnshift _ (TExists _ _ _) THExists = THExists
tyHeadUnshift _ TSize THSize = THSize
tyHeadUnshift _ TExtSize THExtSize = THExtSize
tyHeadUnshift _ TSize0 THSize0 = THSize0
tyHeadUnshift _ (TSizeUp _) THSizeUp = THSizeUp
tyHeadUnshift _ (TSizeFin _) THSizeFin = THSizeFin
tyHeadUnshift _ TSizeInfty THSizeInfty = THSizeInfty
tyHeadUnshift _ (TSizeLt SortSize _ _) THSizeLtFin = THSizeLtFin
tyHeadUnshift _ (TSizeLt SortExtSize _ _) THSizeLtExt = THSizeLtExt
tyHeadUnshift _ (TSizeLe SortSize _ _) THSizeLeFin = THSizeLeFin
tyHeadUnshift _ (TSizeLe SortExtSize _ _) THSizeLeExt = THSizeLeExt
tyHeadUnshift _ (TSizeSub _ _) THSizeSub = THSizeSub
tyHeadUnshift _ (TDelayed SortSize _ _) THDelayedFin = THDelayedFin
tyHeadUnshift _ (TDelayed SortExtSize _ _) THDelayedExt = THDelayedExt
tyHeadUnshift _ (TSizeArr _ _) THSizeArr = THSizeArr

-- | 'Apart' strengthens past a shift.
apartStrengthen :: foreach (c :: Nat) (t1 :: Ty) (t2 :: Ty) -> Apart (shiftTy c t1) (shiftTy c t2) -> Apart t1 t2
apartStrengthen _ (TTm (ELit _)) (TTm (ELit _)) (ApartLit same order) = ApartLit same order
apartStrengthen _ (TTm (EMatch _)) (TTm (EMatch _)) (ApartMatch n) = ApartMatch n
apartStrengthen _ (TArr _ (TTm (EMatch _)) _ _ _) (TArr _ (TTm (EMatch _)) _ _ _) (ApartArrMatch n) = ApartArrMatch n
apartStrengthen _ (TArr _ _ _ _ _) (TArr _ _ _ _ _) (ApartArrMode n) = ApartArrMode n
apartStrengthen _ (TAll _ _ _ _) (TAll _ _ _ _) (ApartAllMode n) = ApartAllMode n
apartStrengthen _ (TPi _ _ _ _ _) (TPi _ _ _ _ _) (ApartPiMode n) = ApartPiMode n
apartStrengthen _ (TPro _ _ _ _) (TPro _ _ _ _) (ApartPro n) = ApartPro n
apartStrengthen _ (TCon _) (TCon _) (ApartCon n) = ApartCon n
apartStrengthen c t1 t2 (ApartHead h1 h2 n) = ApartHead (tyHeadUnshift c t1 h1) (tyHeadUnshift c t2 h2) n

-- | Outcome of strengthening a 'FunView' past a shift.
type FunViewUnshift :: Nat -> Ty -> TermMode -> Ty -> Ty -> Ty -> Type
data FunViewUnshift c t tm mp' a' b' where
    FunViewUnshift ::
        Is mp ->
        Is a ->
        Is b ->
        mp' :~: shiftTy c mp ->
        a' :~: shiftTy c a ->
        b' :~: shiftTy (Succ c) b ->
        FunView t tm mp a b ->
        FunViewUnshift c t tm mp' a' b'

-- | Invert @FunView (shiftTy c t) mp' a' b'@.
funViewUnshift :: foreach (c :: Nat) (t :: Ty) -> FunView (shiftTy c t) tm mp' a' b' -> FunViewUnshift c t tm mp' a' b'
funViewUnshift c (TArr _ _ mp a b) OrdinaryFun = case shiftShiftTy (LEZero :: LE Zero c) b of
    Refl -> FunViewUnshift (Is mp) (Is a) (Is (shiftTy Zero b)) Refl Refl Refl OrdinaryFun
funViewUnshift _ (TPi _ _ mp a b) RetainedFun = FunViewUnshift (Is mp) (Is a) (Is b) Refl Refl Refl RetainedFun

-- | Strengthen a family branch selection past a shift.
selectedStrengthen ::
    forall i rhs.
    foreach (c :: Nat) (rules :: List FamilyRule) (args :: List U) (env :: List U) ->
    SelectedAt rules i (shiftUs c args) rhs (shiftUs c env) ->
    SelectedAt rules i args rhs env
selectedStrengthen c rules args env sel =
    case substShiftUs c (UCon Zero Zero []) args of
        Refl -> case substShiftUs c (UCon Zero Zero []) env of
            Refl -> substSelected c (UCon Zero Zero []) rules (shiftUs c args) sel

-- | 'LamValue' strengthens past a shift.
lamValueUnshift :: foreach (c :: Nat) (v :: Expr) -> LamValue (shiftE c v) -> LamValue v
lamValueUnshift c v lv = case substShiftE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) v of
    Refl -> lamSubst c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) lv

-- | 'FieldsReady' strengthens past a shift.
readyUnshift :: foreach (c :: Nat) (es :: List Expr) -> FieldsReady ELit ord (shiftEs c es) -> FieldsReady ELit ord es
readyUnshift c es ok = case substShiftEs c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) es of
    Refl -> readySubst c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) (shiftEs c es) ok

-- | 'SameKindTag' strengthens past a shift.
sameKindTagUnshift ::
    foreach (c :: Nat) (k1 :: Kind) (k2 :: Kind) ->
    SameKindTag (shiftKind c k1) (shiftKind c k2) ->
    SameKindTag k1 k2
sameKindTagUnshift c k1 k2 tags = case substShiftK c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) k1 of
    Refl -> case substShiftK c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) k2 of
        Refl -> substSameKindTag c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) (shiftKind c k1) (shiftKind c k2) tags

-- | Unshift an expression equation @shiftE c e :~: e'@ using 'substShiftE'.
unshiftE ::
    forall e'.
    foreach (c :: Nat) (e :: Expr) ->
    shiftE c e :~: e' ->
    e :~: substE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e'
unshiftE c e Refl = case substShiftE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e of
    Refl -> Refl

-- | Unshift a type equation @shiftTy c t :~: t'@ using 'substShiftTy'.
unshiftTy ::
    forall t'.
    foreach (c :: Nat) (t :: Ty) ->
    shiftTy c t :~: t' ->
    t :~: substTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t'
unshiftTy c t Refl = case substShiftTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t of
    Refl -> Refl
