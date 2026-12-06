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
    shiftSubstFreshE (..),
    shiftSubstFreshEs (..),
    freshZeroUnshift (..),
    ShiftTwoSwap (..),
    shiftTwoSwap (..),
    LookupStr (..),
    lookupStrengthen (..),
    LookupShiftTyInv (..),
    lookupShiftTyInv (..),
    ShiftConSpineInv (..),
    shiftTConSpineInv (..),
    InstSlotAtShiftInv (..),
    instSlotAtShiftInv (..),
    typeRetKindUnshift (..),
    rigidHeadUnshift (..),
    tyHeadUnshift (..),
    apartStrengthen (..),
    FunViewUnshift (..),
    funViewUnshift (..),
    selectedStrengthen (..),
    valueStrengthenShift (..),
    WitnessStr (..),
    witnessStrengthenShift (..),
    StrengthenStep (..),
    stepStrengthenShift (..),
    stepStrengthenShiftEq (..),
    StrengthenSteps (..),
    stepsToStrengthenShift (..),
    stepsToStrengthenShiftEq (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Insert (..), Is (..), Is2 (..), entryAt, isConSpineVal, shiftShiftEntry)
import DHCore.Dep.EraseThm.Step (stepTarget)
import DHCore.Dep.Family.Equation (FamilyRule)
import DHCore.Dep.Family.Select (SelectedAt)
import DHCore.Dep.Fresh (
    FreshCo (..),
    FreshE (..),
    FreshEs,
    FreshK,
    FreshRArg (..),
    FreshRCo,
    FreshRepl (..),
    FreshTy (..),
    FreshTys,
    adjacentShiftCo,
    adjacentShiftE,
    adjacentShiftEs,
    adjacentShiftK,
    adjacentShiftRArg,
    adjacentShiftRCo,
    adjacentShiftTy,
    adjacentShiftTys,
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
    shiftSubstTy,
    shiftSubstTys,
    substShiftCo,
    substShiftE,
    substShiftEs,
    substShiftK,
    substShiftRArg,
    substShiftRArgs,
    substShiftRCo,
    substShiftTy,
    substShiftTys,
 )
import DHCore.Dep.Par (substSelected)
import DHCore.Dep.Retained (FunView (..))
import DHCore.Dep.Sig (Slot, instSlotAt (..))
import DHCore.Dep.Step (PackedWitness (..), Step, StepsTo, Value, stepUnique)
import DHCore.Dep.StepLemmas (
    shiftInstSlotAt,
    shiftPackWitness,
    shiftTConSpine,
    stepShift,
    stepSubst,
    substInstSlotAt,
    substTConSpine,
    valueSubst,
 )
import DHCore.Dep.Syntax (
    Co (..),
    ConSpine (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Repl (..),
    Ty (..),
    adjustPackWitness (..),
    cohEvidence (..),
    shiftCo (..),
    shiftE (..),
    shiftEs (..),
    shiftKind (..),
    shiftRArg (..),
    shiftRArgs (..),
    shiftRCo (..),
    shiftRepl (..),
    shiftTy (..),
    shiftTys (..),
    substCo (..),
    substE (..),
    substEs (..),
    substKind (..),
    substRArg (..),
    substRArgs (..),
    substRCo (..),
    substTy (..),
    substTys (..),
    tConSpine (..),
    tyArgs (..),
    unitBody (..),
 )
import DHCore.Dep.Typing (Apart (..), Entry (..), Lookup (..), LookupEntry (..), RigidHead (..), Sig, TyHead (..), TypeRetKind (..), shiftEntry (..))
import DHCore.Dep.Untyped (U (..), shiftU (..), shiftUs (..), substShiftU, substShiftUs, substU (..), substUs (..))
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (leRefl, ltZeroSucc)
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Closed unit type used inside dummy replacements.
type DummyUnit = TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))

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
freshDummyRepl = FreshRepl freshDummy (FRArgRANom (FCoCoRefl freshDummy)) (FEETy freshDummy)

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

-- | 'RigidHead' strengthens past a shift.
rigidHeadUnshift :: foreach (c :: Nat) (f :: Ty) -> RigidHead (shiftTy c f) -> RigidHead f
rigidHeadUnshift _ (TCon _) RigidCon = RigidCon
rigidHeadUnshift c (TApp f _) (RigidApp h) = RigidApp (rigidHeadUnshift c f h)

-- | 'TyHead' strengthens past a shift.
tyHeadUnshift :: foreach (c :: Nat) (t :: Ty) -> TyHead (shiftTy c t) h -> TyHead t h
tyHeadUnshift _ (TArr _ _ _) THArr = THArr
tyHeadUnshift _ (TAll _ _ _) THAll = THAll
tyHeadUnshift _ (TPi _ _ _) THPi = THPi
tyHeadUnshift _ (TCoArr _ _ _) THCoArr = THCoArr
tyHeadUnshift _ (TCoArrR _ _ _) THCoArrR = THCoArrR
tyHeadUnshift _ (TCon _) THCon = THCon
tyHeadUnshift _ (TPro _ _ _ _) THPro = THPro
tyHeadUnshift c (TApp f _) (THApp h) = THApp (rigidHeadUnshift c f h)
tyHeadUnshift _ TMatchability THMatchability = THMatchability
tyHeadUnshift _ (TPrim _) THPrim = THPrim
tyHeadUnshift _ (TExists _ _ _) THExists = THExists

-- | 'Apart' strengthens past a shift.
apartStrengthen :: foreach (c :: Nat) (t1 :: Ty) (t2 :: Ty) -> Apart (shiftTy c t1) (shiftTy c t2) -> Apart t1 t2
apartStrengthen _ (TTm (ELit _)) (TTm (ELit _)) (ApartLit same order) = ApartLit same order
apartStrengthen _ (TTm (EMatch _)) (TTm (EMatch _)) (ApartMatch n) = ApartMatch n
apartStrengthen _ (TArr (TTm (EMatch _)) _ _) (TArr (TTm (EMatch _)) _ _) (ApartArrMatch n) = ApartArrMatch n
apartStrengthen _ (TPro _ _ _ _) (TPro _ _ _ _) (ApartPro n) = ApartPro n
apartStrengthen _ (TCon _) (TCon _) (ApartCon n) = ApartCon n
apartStrengthen c t1 t2 (ApartHead h1 h2 n) = ApartHead (tyHeadUnshift c t1 h1) (tyHeadUnshift c t2 h2) n

-- | Outcome of strengthening a 'FunView' past a shift.
type FunViewUnshift :: Nat -> Ty -> Ty -> Ty -> Type
data FunViewUnshift c t a' b' where
    FunViewUnshift ::
        Is a ->
        Is b ->
        a' :~: shiftTy c a ->
        b' :~: shiftTy (Succ c) b ->
        FunView t a b ->
        FunViewUnshift c t a' b'

-- | Invert @FunView (shiftTy c t) a' b'@.
funViewUnshift :: foreach (c :: Nat) (t :: Ty) -> FunView (shiftTy c t) a' b' -> FunViewUnshift c t a' b'
funViewUnshift c (TArr _ a b) OrdinaryFun = case shiftShiftTy (LEZero :: LE Zero c) b of
    Refl -> FunViewUnshift (Is a) (Is (shiftTy Zero b)) Refl Refl OrdinaryFun
funViewUnshift _ (TPi _ a b) RetainedFun = FunViewUnshift (Is a) (Is b) Refl Refl RetainedFun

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

-- | 'Value' strengthens past a shift.
valueStrengthenShift ::
    foreach (sig :: Sig) (c :: Nat) (v :: Expr) ->
    Value sig (shiftE c v) ->
    Value sig v
valueStrengthenShift sig c v val = case substShiftE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) v of
    Refl -> valueSubst sig c (RANom (CoRefl unitBody)) (ETy unitBody) Refl (shiftE c v) val

-- | Outcome of strengthening a 'PackedWitness' past a shift.
type WitnessStr :: Sig -> Nat -> Expr -> Ty -> Ty -> Type
data WitnessStr sig c terminal schema w' where
    WitnessStr ::
        Is w ->
        w' :~: shiftTy c w ->
        PackedWitness sig terminal schema w ->
        WitnessStr sig c terminal schema w'

-- | Strengthen a 'PackedWitness' past a shift.
witnessStrengthenShift ::
    foreach (sig :: Sig) (c :: Nat) (terminal :: Expr) (schema :: Ty) ->
    PackedWitness sig (shiftE c terminal) (shiftTy c schema) w' ->
    WitnessStr sig c terminal schema w'
witnessStrengthenShift sig c (EPack s0 w e) schema (BareWitness v) =
    case shiftTyInj c s0 schema Refl of
        Refl -> WitnessStr (Is w) Refl (BareWitness (valueStrengthenShift sig c e v))
witnessStrengthenShift sig c (ECastR (EPack (TExists f k1 b1) w e) co) (TExists _ k2 _) (CastWitness v) =
    let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f k1 b1) w e) co
     in case shiftPackWitness c k2 w marker of
            Refl -> WitnessStr (Is (adjustPackWitness k2 w marker)) Refl (CastWitness (valueStrengthenShift sig c e v))

-- | Outcome of strengthening a single reduction step past a shift.
type StrengthenStep :: Sig -> Nat -> Expr -> Expr -> Type
data StrengthenStep sig c e e' where
    StrengthenStep ::
        Is e0' ->
        e' :~: shiftE c e0' ->
        Step sig e e0' ->
        StrengthenStep sig c e e'

-- | Lemma C.11 part 7 (shifted form): a step from @shiftE c e@ comes from a step from @e@.
stepStrengthenShift ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) ->
    Step sig (shiftE c e) e' ->
    StrengthenStep sig c e e'
stepStrengthenShift sig c e st =
    case stepTarget sig (shiftE c e) st of
        Is e' -> case substShiftE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e of
            Refl ->
                let st0 = stepSubst sig c (RANom (CoRefl unitBody)) (ETy unitBody) Refl (shiftE c e) st
                    st1 = stepShift sig c e st0
                 in case stepUnique st st1 of
                        eq -> StrengthenStep (Is (substE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e')) eq st0

-- | Lemma C.11 part 7 (exact shifted target): @Step sig (shiftE c e) (shiftE c e') -> Step sig e e'@.
stepStrengthenShiftEq ::
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) (e' :: Expr) ->
    Step sig (shiftE c e) (shiftE c e') ->
    Step sig e e'
stepStrengthenShiftEq sig c e e' st = case stepStrengthenShift sig c e st of
    StrengthenStep (Is e0') eq st0 -> case shiftEInj c e' e0' eq of
        Refl -> st0

-- | Outcome of strengthening a multi-step reduction trace past a shift.
type StrengthenSteps :: Sig -> Nat -> Expr -> Expr -> Type
data StrengthenSteps sig c e e' where
    StrengthenSteps ::
        Is e0' ->
        e' :~: shiftE c e0' ->
        StepsTo sig e e0' ->
        StrengthenSteps sig c e e'

-- | Strengthen a multi-step 'StepsTo' trace past a shift.
stepsToStrengthenShift ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) ->
    StepsTo sig (shiftE c e) e' ->
    StrengthenSteps sig c e e'
stepsToStrengthenShift _ _ e StarRefl = StrengthenSteps (Is e) Refl StarRefl
stepsToStrengthenShift sig c e (StarStep st rest) = case stepStrengthenShift sig c e st of
    StrengthenStep (Is e1) Refl st0 -> case stepsToStrengthenShift sig c e1 rest of
        StrengthenSteps e2 eq2 rest0 -> StrengthenSteps e2 eq2 (StarStep st0 rest0)

-- | Strengthen a 'StepsTo' trace with a known shifted target.
stepsToStrengthenShiftEq ::
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) (e' :: Expr) ->
    StepsTo sig (shiftE c e) (shiftE c e') ->
    StepsTo sig e e'
stepsToStrengthenShiftEq sig c e e' tr = case stepsToStrengthenShift sig c e tr of
    StrengthenSteps (Is e0') eq tr0 -> case shiftEInj c e' e0' eq of
        Refl -> tr0
