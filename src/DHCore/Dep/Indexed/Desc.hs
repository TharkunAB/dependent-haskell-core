{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Generic scope-indexed four-variable-sort syntax spine and proofs.

See Note [Scope-indexed Desc transport].
-}
module DHCore.Dep.Indexed.Desc (
    -- * Scope-indexed four-variable-sort spine
    STm4 (..),
    SArg4 (..),
    SRepl4 (..),
    forgetTm4 (..),
    forgetTms4 (..),
    forgetArg4 (..),
    forgetArgs4 (..),
    forgetRepl4 (..),

    -- * Finite images and elaboration
    SImage4 (..),
    SImages4 (..),
    SArgImage4 (..),
    SArgsImage4 (..),
    elaborateTm4,
    elaborateTms4,
    elaborateArg4,
    elaborateArgs4,

    -- * Boundary weakening and recovery
    fixedIndex,
    fixedBoundIndex,
    noSuccessor,
    recoverIndex,
    recoverSucc,
    sfixedBoundTm4,
    sfixedBoundTms4,
    sfixedBoundArg4,
    sfixedBoundArgs4,
    srecoverTm4,
    srecoverTms4,
    srecoverArg4,
    srecoverArgs4,

    -- * Bounded weakening and substitution
    forgetPosition (..),
    forgetThick,
    sshiftTm4 (..),
    sshiftTms4 (..),
    sshiftArg4 (..),
    sshiftArgs4 (..),
    forgetSShiftTm4,
    forgetSShiftTms4,
    forgetSShiftArg4,
    forgetSShiftArgs4,
    sunderBinder4 (..),
    forgetSUnderBinder4,
    sreplaceTy4 (..),
    sreplaceCo4 (..),
    sreplaceRCo4 (..),
    sreplaceE4 (..),
    sreplaceSizeOrd4 (..),
    sreplaceSizeSub4 (..),
    forgetSReplaceTy4,
    forgetSReplaceCo4,
    forgetSReplaceRCo4,
    forgetSReplaceE4,
    forgetSReplaceSizeOrd4,
    forgetSReplaceSizeSub4,
    ssubstTm4 (..),
    ssubstTms4 (..),
    ssubstArg4 (..),
    ssubstArgs4 (..),
    forgetSSubstTm4,
    forgetSSubstTms4,
    forgetSSubstArg4,
    forgetSSubstArgs4,

    -- * Deep forcing
    positionSize,
    ssizeTm4,
    ssizeTms4,
    ssizeArg4,
    ssizeArgs4,
) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Arith (LE (..), ltLeTrans, shiftVarLt)
import DHCore.Dep.Desc (
    Arg4 (..),
    Repl4 (..),
    Tm4 (..),
    VarSort (..),
    shiftArg4 (..),
    shiftArgs4 (..),
    shiftRepl4 (..),
    shiftTm4 (..),
    shiftTms4 (..),
    substArg4 (..),
    substArgs4 (..),
    substTm4 (..),
    substTms4 (..),
    substVar4 (..),
 )
import DHCore.Dep.Indexed.Syntax (Position (..), Scope (..), finiteBound, position)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Kind (Type)
import Data.List.Thinning.Dependent (
    ThickFinView (..),
    finToNatShift,
    shiftFinAt (..),
    thickEq,
    thickFin (..),
    thickFinEq,
    thickFinShift,
    thickFinView,
    thickShiftVar,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Scope-indexed Desc transport]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'STm4' and 'SArg4' mirror 'Tm4' and 'Arg4' from "DHCore.Dep.Desc" at a finite
'Scope' ('Bounds d n'). Type and expression variables carry 'Fin n'. Coercion
and representational coercion variables carry 'Fin d'. Under one binder
('SAUnder'), both bounds increment by one.

Elaboration, boundary fixed-point proofs, bounded shifting, bounded
substitution, parameter instantiation, and deep forcing prove once here on
'STm4' and transport through "DHCore.Dep.Indexed.View" into
"DHCore.Dep.Indexed", "DHCore.Dep.Indexed.Fixed",
"DHCore.Dep.Indexed.Operations", "DHCore.Dep.Indexed.Params", and
"DHCore.Dep.Scoped". This retires @scripts/GenDep/{Indexed,Syntax}.hs@ and
@scripts/gen-dep.hs@ with zero downstream proof churn.
-}

-- | A scope-indexed generic four-variable-sort term.
type STm4 :: Type -> Scope -> Type
data STm4 tag s where
    SDVarTy :: Fin n -> STm4 tag (Bounds d n)
    SDVarCo :: Fin d -> STm4 tag (Bounds d n)
    SDVarRCo :: Fin d -> STm4 tag (Bounds d n)
    SDVarE :: Fin n -> STm4 tag (Bounds d n)
    SDVarSizeOrd :: Fin d -> STm4 tag (Bounds d n)
    SDVarSizeSub :: Fin d -> STm4 tag (Bounds d n)
    SDCon :: tag -> List (SArg4 tag (Bounds d n)) -> STm4 tag (Bounds d n)

-- | One scope-indexed constructor field.
type SArg4 :: Type -> Scope -> Type
data SArg4 tag s where
    SAOne :: STm4 tag s -> SArg4 tag s
    SAMany :: List (STm4 tag s) -> SArg4 tag s
    SAUnder :: SArg4 tag (Bounds (Succ d) (Succ n)) -> SArg4 tag (Bounds d n)

-- | A scope-indexed simultaneous six-sort replacement.
type SRepl4 :: Type -> Scope -> Type
data SRepl4 tag s = SRepl4 (STm4 tag s) (STm4 tag s) (STm4 tag s) (STm4 tag s) (STm4 tag s) (STm4 tag s)

-- | Forget finite bounds on a generic term.
forgetTm4 :: forall {tag} {s :: Scope}. STm4 tag s -> Tm4 tag
forgetTm4 (SDVarTy i) = DVar VTy (finToNat i)
forgetTm4 (SDVarCo i) = DVar VCo (finToNat i)
forgetTm4 (SDVarRCo i) = DVar VRCo (finToNat i)
forgetTm4 (SDVarE i) = DVar VEx (finToNat i)
forgetTm4 (SDVarSizeOrd i) = DVar VSizeOrd (finToNat i)
forgetTm4 (SDVarSizeSub i) = DVar VSizeSub (finToNat i)
forgetTm4 (SDCon tag args) = DCon tag (forgetArgs4 args)

-- | Forget finite bounds on a generic term list.
forgetTms4 :: forall {tag} {s :: Scope}. List (STm4 tag s) -> List (Tm4 tag)
forgetTms4 [] = []
forgetTms4 (t : ts) = forgetTm4 t : forgetTms4 ts

-- | Forget finite bounds on one generic field.
forgetArg4 :: forall {tag} {s :: Scope}. SArg4 tag s -> Arg4 tag
forgetArg4 (SAOne t) = AOne (forgetTm4 t)
forgetArg4 (SAMany ts) = AMany (forgetTms4 ts)
forgetArg4 (SAUnder a) = AUnder (forgetArg4 a)

-- | Forget finite bounds on a generic field list.
forgetArgs4 :: forall {tag} {s :: Scope}. List (SArg4 tag s) -> List (Arg4 tag)
forgetArgs4 [] = []
forgetArgs4 (a : as) = forgetArg4 a : forgetArgs4 as

-- | Forget finite bounds on a generic replacement.
forgetRepl4 :: forall {tag} {s :: Scope}. SRepl4 tag s -> Repl4 tag
forgetRepl4 (SRepl4 t co rco e so ss) = Repl4 (forgetTm4 t) (forgetTm4 co) (forgetTm4 rco) (forgetTm4 e) (forgetTm4 so) (forgetTm4 ss)

-- | A scoped generic term that forgets to the given raw generic term.
type SImage4 :: forall {tag}. Scope -> Tm4 tag -> Type
data SImage4 s raw where
    SImage4 :: foreach (v :: STm4 tag s) -> forgetTm4 v :~: raw -> SImage4 s raw

-- | A scoped generic term list that forgets to the given raw generic term list.
type SImages4 :: forall {tag}. Scope -> List (Tm4 tag) -> Type
data SImages4 s raw where
    SImages4 :: foreach (v :: List (STm4 tag s)) -> forgetTms4 v :~: raw -> SImages4 s raw

-- | A scoped generic field that forgets to the given raw generic field.
type SArgImage4 :: forall {tag}. Scope -> Arg4 tag -> Type
data SArgImage4 s raw where
    SArgImage4 :: foreach (v :: SArg4 tag s) -> forgetArg4 v :~: raw -> SArgImage4 s raw

-- | A scoped generic field list that forgets to the given raw generic field list.
type SArgsImage4 :: forall {tag}. Scope -> List (Arg4 tag) -> Type
data SArgsImage4 s raw where
    SArgsImage4 :: foreach (v :: List (SArg4 tag s)) -> forgetArgs4 v :~: raw -> SArgsImage4 s raw

-- | Elaborate one raw generic term into finite scope @Bounds d n@.
elaborateTm4 :: forall {tag}. foreach (d :: Nat) (n :: Nat) (raw :: Tm4 tag) -> Maybe (SImage4 (Bounds d n) raw)
elaborateTm4 _ n (DVar VTy x) = position n x >>=? \(Position i) -> Just (SImage4 (SDVarTy i) Refl)
elaborateTm4 d _ (DVar VCo x) = position d x >>=? \(Position i) -> Just (SImage4 (SDVarCo i) Refl)
elaborateTm4 d _ (DVar VRCo x) = position d x >>=? \(Position i) -> Just (SImage4 (SDVarRCo i) Refl)
elaborateTm4 _ n (DVar VEx x) = position n x >>=? \(Position i) -> Just (SImage4 (SDVarE i) Refl)
elaborateTm4 d _ (DVar VSizeOrd x) = position d x >>=? \(Position i) -> Just (SImage4 (SDVarSizeOrd i) Refl)
elaborateTm4 d _ (DVar VSizeSub x) = position d x >>=? \(Position i) -> Just (SImage4 (SDVarSizeSub i) Refl)
elaborateTm4 d n (DCon tag args) =
    elaborateArgs4 d n args >>=? \(SArgsImage4 sargs Refl) -> Just (SImage4 (SDCon tag sargs) Refl)

-- | Elaborate a raw generic term list into finite scope @Bounds d n@.
elaborateTms4 :: forall {tag}. foreach (d :: Nat) (n :: Nat) (raw :: List (Tm4 tag)) -> Maybe (SImages4 (Bounds d n) raw)
elaborateTms4 _ _ [] = Just (SImages4 [] Refl)
elaborateTms4 d n (t : ts) =
    elaborateTm4 d n t >>=? \(SImage4 y Refl) ->
        elaborateTms4 d n ts >>=? \(SImages4 ys Refl) -> Just (SImages4 (y : ys) Refl)

-- | Elaborate one raw generic field into finite scope @Bounds d n@.
elaborateArg4 :: forall {tag}. foreach (d :: Nat) (n :: Nat) (raw :: Arg4 tag) -> Maybe (SArgImage4 (Bounds d n) raw)
elaborateArg4 d n (AOne t) =
    elaborateTm4 d n t >>=? \(SImage4 y Refl) -> Just (SArgImage4 (SAOne y) Refl)
elaborateArg4 d n (AMany ts) =
    elaborateTms4 d n ts >>=? \(SImages4 ys Refl) -> Just (SArgImage4 (SAMany ys) Refl)
elaborateArg4 d n (AUnder a) =
    elaborateArg4 (Succ d) (Succ n) a >>=? \(SArgImage4 sa Refl) -> Just (SArgImage4 (SAUnder sa) Refl)

-- | Elaborate a raw generic field list into finite scope @Bounds d n@.
elaborateArgs4 :: forall {tag}. foreach (d :: Nat) (n :: Nat) (raw :: List (Arg4 tag)) -> Maybe (SArgsImage4 (Bounds d n) raw)
elaborateArgs4 _ _ [] = Just (SArgsImage4 [] Refl)
elaborateArgs4 d n (a : as) =
    elaborateArg4 d n a >>=? \(SArgImage4 sa Refl) ->
        elaborateArgs4 d n as >>=? \(SArgsImage4 sas Refl) -> Just (SArgsImage4 (sa : sas) Refl)

-- | Weakening at the upper bound leaves a finite index unchanged.
fixedIndex :: foreach (n :: Nat) (i :: Fin n) -> shiftVar n (finToNat i) :~: finToNat i
fixedIndex n i = shiftVarLt n (finToNat i) (finiteBound i)

-- | Weakening at an upper bound at least @d@ leaves a @Fin d@ index unchanged.
fixedBoundIndex :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (i :: Fin d) -> shiftVar n (finToNat i) :~: finToNat i
fixedBoundIndex _ n le i = shiftVarLt n (finToNat i) (ltLeTrans (finiteBound i) le)

-- | A natural number cannot equal its own successor.
noSuccessor :: foreach (x :: Nat) -> Succ x :~: x -> a
noSuccessor Zero eq = case eq of {}
noSuccessor (Succ x) Refl = noSuccessor x Refl

-- | Recover a finite index from its weakening equation.
recoverIndex :: foreach (n :: Nat) (x :: Nat) -> shiftVar n x :~: x -> Position n x
recoverIndex Zero x eq = noSuccessor x eq
recoverIndex (Succ n) x eq = recoverSucc n x eq

-- | Step case for 'recoverIndex'.
recoverSucc :: foreach (n :: Nat) (x :: Nat) -> shiftVar (Succ n) x :~: x -> Position (Succ n) x
recoverSucc _ Zero Refl = Position FZ
recoverSucc n (Succ x) Refl = case recoverIndex n x Refl of Position i -> Position (FS i)

-- | A generic term in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
sfixedBoundTm4 :: forall {tag}. foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: STm4 tag (Bounds d n)) -> shiftTm4 n (forgetTm4 v) :~: forgetTm4 v
sfixedBoundTm4 _ n _ (SDVarTy i) = case fixedIndex n i of Refl -> Refl
sfixedBoundTm4 d n le (SDVarCo i) = case fixedBoundIndex d n le i of Refl -> Refl
sfixedBoundTm4 d n le (SDVarRCo i) = case fixedBoundIndex d n le i of Refl -> Refl
sfixedBoundTm4 _ n _ (SDVarE i) = case fixedIndex n i of Refl -> Refl
sfixedBoundTm4 d n le (SDVarSizeOrd i) = case fixedBoundIndex d n le i of Refl -> Refl
sfixedBoundTm4 d n le (SDVarSizeSub i) = case fixedBoundIndex d n le i of Refl -> Refl
sfixedBoundTm4 d n le (SDCon _ args) = case sfixedBoundArgs4 d n le args of Refl -> Refl

-- | 'sfixedBoundTm4' on a generic term list.
sfixedBoundTms4 :: forall {tag}. foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (vs :: List (STm4 tag (Bounds d n))) -> shiftTms4 n (forgetTms4 vs) :~: forgetTms4 vs
sfixedBoundTms4 _ _ _ [] = Refl
sfixedBoundTms4 d n le (v : vs) = case sfixedBoundTm4 d n le v of
    Refl -> case sfixedBoundTms4 d n le vs of Refl -> Refl

-- | 'sfixedBoundTm4' on one generic field.
sfixedBoundArg4 :: forall {tag}. foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (a :: SArg4 tag (Bounds d n)) -> shiftArg4 n (forgetArg4 a) :~: forgetArg4 a
sfixedBoundArg4 d n le (SAOne t) = case sfixedBoundTm4 d n le t of Refl -> Refl
sfixedBoundArg4 d n le (SAMany ts) = case sfixedBoundTms4 d n le ts of Refl -> Refl
sfixedBoundArg4 d n le (SAUnder a) = case sfixedBoundArg4 (Succ d) (Succ n) (LESucc le) a of Refl -> Refl

-- | 'sfixedBoundArg4' on a generic field list.
sfixedBoundArgs4 :: forall {tag}. foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (as :: List (SArg4 tag (Bounds d n))) -> shiftArgs4 n (forgetArgs4 as) :~: forgetArgs4 as
sfixedBoundArgs4 _ _ _ [] = Refl
sfixedBoundArgs4 d n le (a : as) = case sfixedBoundArg4 d n le a of
    Refl -> case sfixedBoundArgs4 d n le as of Refl -> Refl

-- | Reconstruct the finite image of a generic term fixed by weakening at @n@.
srecoverTm4 :: forall {tag}. foreach (n :: Nat) (raw :: Tm4 tag) -> shiftTm4 n raw :~: raw -> SImage4 (Bounds n n) raw
srecoverTm4 n (DVar VTy x) Refl = case recoverIndex n x Refl of Position i -> SImage4 (SDVarTy i) Refl
srecoverTm4 n (DVar VCo x) Refl = case recoverIndex n x Refl of Position i -> SImage4 (SDVarCo i) Refl
srecoverTm4 n (DVar VRCo x) Refl = case recoverIndex n x Refl of Position i -> SImage4 (SDVarRCo i) Refl
srecoverTm4 n (DVar VEx x) Refl = case recoverIndex n x Refl of Position i -> SImage4 (SDVarE i) Refl
srecoverTm4 n (DVar VSizeOrd x) Refl = case recoverIndex n x Refl of Position i -> SImage4 (SDVarSizeOrd i) Refl
srecoverTm4 n (DVar VSizeSub x) Refl = case recoverIndex n x Refl of Position i -> SImage4 (SDVarSizeSub i) Refl
srecoverTm4 n (DCon tag args) Refl = case srecoverArgs4 n args Refl of
    SArgsImage4 sargs Refl -> SImage4 (SDCon tag sargs) Refl

-- | 'srecoverTm4' on a generic term list.
srecoverTms4 :: forall {tag}. foreach (n :: Nat) (raw :: List (Tm4 tag)) -> shiftTms4 n raw :~: raw -> SImages4 (Bounds n n) raw
srecoverTms4 _ [] Refl = SImages4 [] Refl
srecoverTms4 n (t : ts) Refl = case srecoverTm4 n t Refl of
    SImage4 y Refl -> case srecoverTms4 n ts Refl of
        SImages4 ys Refl -> SImages4 (y : ys) Refl

-- | 'srecoverTm4' on one generic field.
srecoverArg4 :: forall {tag}. foreach (n :: Nat) (raw :: Arg4 tag) -> shiftArg4 n raw :~: raw -> SArgImage4 (Bounds n n) raw
srecoverArg4 n (AOne t) Refl = case srecoverTm4 n t Refl of
    SImage4 y Refl -> SArgImage4 (SAOne y) Refl
srecoverArg4 n (AMany ts) Refl = case srecoverTms4 n ts Refl of
    SImages4 ys Refl -> SArgImage4 (SAMany ys) Refl
srecoverArg4 n (AUnder a) Refl = case srecoverArg4 (Succ n) a Refl of
    SArgImage4 sa Refl -> SArgImage4 (SAUnder sa) Refl

-- | 'srecoverArg4' on a generic field list.
srecoverArgs4 :: forall {tag}. foreach (n :: Nat) (raw :: List (Arg4 tag)) -> shiftArgs4 n raw :~: raw -> SArgsImage4 (Bounds n n) raw
srecoverArgs4 _ [] Refl = SArgsImage4 [] Refl
srecoverArgs4 n (a : as) Refl = case srecoverArg4 n a Refl of
    SArgImage4 sa Refl -> case srecoverArgs4 n as Refl of
        SArgsImage4 sas Refl -> SArgsImage4 (sa : sas) Refl

-- | Forget the optional remaining finite index.
forgetPosition :: forall {n :: Nat}. Maybe (Fin n) -> Maybe Nat
forgetPosition Nothing = Nothing
forgetPosition (Just i) = Just (finToNat i)

-- | Bounded thickening agrees with raw thickening.
forgetThick ::
    forall {n :: Nat}.
    foreach (cut :: Fin (Succ n)) (x :: Fin (Succ n)) ->
    forgetPosition (thickFin cut x) :~: thick (finToNat cut) (finToNat x)
forgetThick cut x = case thickFinView cut x of
    ThickEq -> case thickFinEq cut of Refl -> case thickEq (finToNat cut) of Refl -> Refl
    ThickNeq j Refl -> case thickFinShift cut j of Refl -> case finToNatShift cut j of Refl -> case thickShiftVar (finToNat cut) (finToNat j) of Refl -> Refl

-- | Shift a bounded generic term.
sshiftTm4 :: forall {tag} {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> STm4 tag (Bounds d n) -> STm4 tag (Bounds (Succ d) (Succ n))
sshiftTm4 _ t (SDVarTy x) = SDVarTy (shiftFinAt t x)
sshiftTm4 c _ (SDVarCo x) = SDVarCo (shiftFinAt c x)
sshiftTm4 c _ (SDVarRCo x) = SDVarRCo (shiftFinAt c x)
sshiftTm4 _ t (SDVarE x) = SDVarE (shiftFinAt t x)
sshiftTm4 c _ (SDVarSizeOrd x) = SDVarSizeOrd (shiftFinAt c x)
sshiftTm4 c _ (SDVarSizeSub x) = SDVarSizeSub (shiftFinAt c x)
sshiftTm4 c t (SDCon tag args) = SDCon tag (sshiftArgs4 c t args)

-- | Shift a bounded generic term list.
sshiftTms4 :: forall {tag} {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> List (STm4 tag (Bounds d n)) -> List (STm4 tag (Bounds (Succ d) (Succ n)))
sshiftTms4 _ _ [] = []
sshiftTms4 c t (x : xs) = sshiftTm4 c t x : sshiftTms4 c t xs

-- | Shift one bounded generic field.
sshiftArg4 :: forall {tag} {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> SArg4 tag (Bounds d n) -> SArg4 tag (Bounds (Succ d) (Succ n))
sshiftArg4 c t (SAOne x) = SAOne (sshiftTm4 c t x)
sshiftArg4 c t (SAMany xs) = SAMany (sshiftTms4 c t xs)
sshiftArg4 c t (SAUnder a) = SAUnder (sshiftArg4 (FS c) (FS t) a)

-- | Shift a bounded generic field list.
sshiftArgs4 :: forall {tag} {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> List (SArg4 tag (Bounds d n)) -> List (SArg4 tag (Bounds (Succ d) (Succ n)))
sshiftArgs4 _ _ [] = []
sshiftArgs4 c t (a : as) = sshiftArg4 c t a : sshiftArgs4 c t as

-- | Bounded generic shift commutes with forgetting bounds.
forgetSShiftTm4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (v :: STm4 tag (Bounds d n)) ->
    forgetTm4 (sshiftTm4 c t v) :~: shiftTm4 (finToNat t) (forgetTm4 v)
forgetSShiftTm4 _ t Refl (SDVarTy x) = case finToNatShift t x of Refl -> Refl
forgetSShiftTm4 c _ Refl (SDVarCo x) = case finToNatShift c x of Refl -> Refl
forgetSShiftTm4 c _ Refl (SDVarRCo x) = case finToNatShift c x of Refl -> Refl
forgetSShiftTm4 _ t Refl (SDVarE x) = case finToNatShift t x of Refl -> Refl
forgetSShiftTm4 c _ Refl (SDVarSizeOrd x) = case finToNatShift c x of Refl -> Refl
forgetSShiftTm4 c _ Refl (SDVarSizeSub x) = case finToNatShift c x of Refl -> Refl
forgetSShiftTm4 c t Refl (SDCon _ args) = case forgetSShiftArgs4 c t Refl args of Refl -> Refl

-- | 'forgetSShiftTm4' on a generic term list.
forgetSShiftTms4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (vs :: List (STm4 tag (Bounds d n))) ->
    forgetTms4 (sshiftTms4 c t vs) :~: shiftTms4 (finToNat t) (forgetTms4 vs)
forgetSShiftTms4 _ _ _ [] = Refl
forgetSShiftTms4 c t Refl (v : vs) = case forgetSShiftTm4 c t Refl v of
    Refl -> case forgetSShiftTms4 c t Refl vs of Refl -> Refl

-- | 'forgetSShiftTm4' on one generic field.
forgetSShiftArg4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (a :: SArg4 tag (Bounds d n)) ->
    forgetArg4 (sshiftArg4 c t a) :~: shiftArg4 (finToNat t) (forgetArg4 a)
forgetSShiftArg4 c t Refl (SAOne x) = case forgetSShiftTm4 c t Refl x of Refl -> Refl
forgetSShiftArg4 c t Refl (SAMany xs) = case forgetSShiftTms4 c t Refl xs of Refl -> Refl
forgetSShiftArg4 c t Refl (SAUnder a) = case forgetSShiftArg4 (FS c) (FS t) Refl a of Refl -> Refl

-- | 'forgetSShiftArg4' on a generic field list.
forgetSShiftArgs4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (as :: List (SArg4 tag (Bounds d n))) ->
    forgetArgs4 (sshiftArgs4 c t as) :~: shiftArgs4 (finToNat t) (forgetArgs4 as)
forgetSShiftArgs4 _ _ _ [] = Refl
forgetSShiftArgs4 c t Refl (a : as) = case forgetSShiftArg4 c t Refl a of
    Refl -> case forgetSShiftArgs4 c t Refl as of Refl -> Refl

-- | Move a generic replacement under one local binder.
sunderBinder4 :: forall {tag} {d :: Nat} {n :: Nat}. SRepl4 tag (Bounds d n) -> SRepl4 tag (Bounds (Succ d) (Succ n))
sunderBinder4 (SRepl4 a co rco e so ss) =
    SRepl4 (sshiftTm4 FZ FZ a) (sshiftTm4 FZ FZ co) (sshiftTm4 FZ FZ rco) (sshiftTm4 FZ FZ e) (sshiftTm4 FZ FZ so) (sshiftTm4 FZ FZ ss)

-- | 'sunderBinder4' commutes with forgetting bounds.
forgetSUnderBinder4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) ->
    forgetRepl4 (sunderBinder4 s) :~: shiftRepl4 Zero (forgetRepl4 s)
forgetSUnderBinder4 (SRepl4 a co rco e so ss) =
    case forgetSShiftTm4 FZ FZ Refl a of
        Refl -> case forgetSShiftTm4 FZ FZ Refl co of
            Refl -> case forgetSShiftTm4 FZ FZ Refl rco of
                Refl -> case forgetSShiftTm4 FZ FZ Refl e of
                    Refl -> case forgetSShiftTm4 FZ FZ Refl so of
                        Refl -> case forgetSShiftTm4 FZ FZ Refl ss of Refl -> Refl

-- | Replace a removed type variable, or keep its thickened finite position.
sreplaceTy4 :: forall {tag} {d :: Nat} {n :: Nat}. SRepl4 tag (Bounds d n) -> Maybe (Fin n) -> STm4 tag (Bounds d n)
sreplaceTy4 _ (Just i) = SDVarTy i
sreplaceTy4 (SRepl4 a _ _ _ _ _) Nothing = a

-- | Replace a removed nominal coercion variable, or keep its thickened finite position.
sreplaceCo4 :: forall {tag} {d :: Nat} {n :: Nat}. SRepl4 tag (Bounds d n) -> Maybe (Fin d) -> STm4 tag (Bounds d n)
sreplaceCo4 _ (Just i) = SDVarCo i
sreplaceCo4 (SRepl4 _ co _ _ _ _) Nothing = co

-- | Replace a removed representational coercion variable, or keep its thickened finite position.
sreplaceRCo4 :: forall {tag} {d :: Nat} {n :: Nat}. SRepl4 tag (Bounds d n) -> Maybe (Fin d) -> STm4 tag (Bounds d n)
sreplaceRCo4 _ (Just i) = SDVarRCo i
sreplaceRCo4 (SRepl4 _ _ rco _ _ _) Nothing = rco

-- | Replace a removed expression variable, or keep its thickened finite position.
sreplaceE4 :: forall {tag} {d :: Nat} {n :: Nat}. SRepl4 tag (Bounds d n) -> Maybe (Fin n) -> STm4 tag (Bounds d n)
sreplaceE4 _ (Just i) = SDVarE i
sreplaceE4 (SRepl4 _ _ _ e _ _) Nothing = e

-- | Replace a removed size-ordering evidence variable, or keep its thickened finite position.
sreplaceSizeOrd4 :: forall {tag} {d :: Nat} {n :: Nat}. SRepl4 tag (Bounds d n) -> Maybe (Fin d) -> STm4 tag (Bounds d n)
sreplaceSizeOrd4 _ (Just i) = SDVarSizeOrd i
sreplaceSizeOrd4 (SRepl4 _ _ _ _ so _) Nothing = so

-- | Replace a removed size-subtyping evidence variable, or keep its thickened finite position.
sreplaceSizeSub4 :: forall {tag} {d :: Nat} {n :: Nat}. SRepl4 tag (Bounds d n) -> Maybe (Fin d) -> STm4 tag (Bounds d n)
sreplaceSizeSub4 _ (Just i) = SDVarSizeSub i
sreplaceSizeSub4 (SRepl4 _ _ _ _ _ ss) Nothing = ss

-- | 'sreplaceTy4' agrees with 'substVar4' at 'VTy'.
forgetSReplaceTy4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (p :: Maybe (Fin n)) ->
    forgetTm4 (sreplaceTy4 s p) :~: substVar4 VTy (forgetRepl4 s) (forgetPosition p)
forgetSReplaceTy4 _ (Just _) = Refl
forgetSReplaceTy4 (SRepl4 _ _ _ _ _ _) Nothing = Refl

-- | 'sreplaceCo4' agrees with 'substVar4' at 'VCo'.
forgetSReplaceCo4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (p :: Maybe (Fin d)) ->
    forgetTm4 (sreplaceCo4 s p) :~: substVar4 VCo (forgetRepl4 s) (forgetPosition p)
forgetSReplaceCo4 _ (Just _) = Refl
forgetSReplaceCo4 (SRepl4 _ _ _ _ _ _) Nothing = Refl

-- | 'sreplaceRCo4' agrees with 'substVar4' at 'VRCo'.
forgetSReplaceRCo4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (p :: Maybe (Fin d)) ->
    forgetTm4 (sreplaceRCo4 s p) :~: substVar4 VRCo (forgetRepl4 s) (forgetPosition p)
forgetSReplaceRCo4 _ (Just _) = Refl
forgetSReplaceRCo4 (SRepl4 _ _ _ _ _ _) Nothing = Refl

-- | 'sreplaceE4' agrees with 'substVar4' at 'VEx'.
forgetSReplaceE4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (p :: Maybe (Fin n)) ->
    forgetTm4 (sreplaceE4 s p) :~: substVar4 VEx (forgetRepl4 s) (forgetPosition p)
forgetSReplaceE4 _ (Just _) = Refl
forgetSReplaceE4 (SRepl4 _ _ _ _ _ _) Nothing = Refl

-- | 'sreplaceSizeOrd4' agrees with 'substVar4' at 'VSizeOrd'.
forgetSReplaceSizeOrd4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (p :: Maybe (Fin d)) ->
    forgetTm4 (sreplaceSizeOrd4 s p) :~: substVar4 VSizeOrd (forgetRepl4 s) (forgetPosition p)
forgetSReplaceSizeOrd4 _ (Just _) = Refl
forgetSReplaceSizeOrd4 (SRepl4 _ _ _ _ _ _) Nothing = Refl

-- | 'sreplaceSizeSub4' agrees with 'substVar4' at 'VSizeSub'.
forgetSReplaceSizeSub4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (p :: Maybe (Fin d)) ->
    forgetTm4 (sreplaceSizeSub4 s p) :~: substVar4 VSizeSub (forgetRepl4 s) (forgetPosition p)
forgetSReplaceSizeSub4 _ (Just _) = Refl
forgetSReplaceSizeSub4 (SRepl4 _ _ _ _ _ _) Nothing = Refl

-- | 'sreplaceTy4' agrees with 'substVar4' at 'VTy', forcing the replacement proof only on a hit.
forgetSReplaceTy4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) (p :: Maybe (Fin n)) ->
    forgetRepl4 s :~: r ->
    forgetTm4 (sreplaceTy4 s p) :~: substVar4 VTy r (forgetPosition p)
forgetSReplaceTy4With _ _ (Just _) _ = Refl
forgetSReplaceTy4With (SRepl4 _ _ _ _ _ _) _ Nothing Refl = Refl

-- | 'sreplaceCo4' agrees with 'substVar4' at 'VCo', forcing the replacement proof only on a hit.
forgetSReplaceCo4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) (p :: Maybe (Fin d)) ->
    forgetRepl4 s :~: r ->
    forgetTm4 (sreplaceCo4 s p) :~: substVar4 VCo r (forgetPosition p)
forgetSReplaceCo4With _ _ (Just _) _ = Refl
forgetSReplaceCo4With (SRepl4 _ _ _ _ _ _) _ Nothing Refl = Refl

-- | 'sreplaceRCo4' agrees with 'substVar4' at 'VRCo', forcing the replacement proof only on a hit.
forgetSReplaceRCo4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) (p :: Maybe (Fin d)) ->
    forgetRepl4 s :~: r ->
    forgetTm4 (sreplaceRCo4 s p) :~: substVar4 VRCo r (forgetPosition p)
forgetSReplaceRCo4With _ _ (Just _) _ = Refl
forgetSReplaceRCo4With (SRepl4 _ _ _ _ _ _) _ Nothing Refl = Refl

-- | 'sreplaceE4' agrees with 'substVar4' at 'VEx', forcing the replacement proof only on a hit.
forgetSReplaceE4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) (p :: Maybe (Fin n)) ->
    forgetRepl4 s :~: r ->
    forgetTm4 (sreplaceE4 s p) :~: substVar4 VEx r (forgetPosition p)
forgetSReplaceE4With _ _ (Just _) _ = Refl
forgetSReplaceE4With (SRepl4 _ _ _ _ _ _) _ Nothing Refl = Refl

-- | 'sreplaceSizeOrd4' agrees with 'substVar4' at 'VSizeOrd', forcing the replacement proof only on a hit.
forgetSReplaceSizeOrd4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) (p :: Maybe (Fin d)) ->
    forgetRepl4 s :~: r ->
    forgetTm4 (sreplaceSizeOrd4 s p) :~: substVar4 VSizeOrd r (forgetPosition p)
forgetSReplaceSizeOrd4With _ _ (Just _) _ = Refl
forgetSReplaceSizeOrd4With (SRepl4 _ _ _ _ _ _) _ Nothing Refl = Refl

-- | 'sreplaceSizeSub4' agrees with 'substVar4' at 'VSizeSub', forcing the replacement proof only on a hit.
forgetSReplaceSizeSub4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) (p :: Maybe (Fin d)) ->
    forgetRepl4 s :~: r ->
    forgetTm4 (sreplaceSizeSub4 s p) :~: substVar4 VSizeSub r (forgetPosition p)
forgetSReplaceSizeSub4With _ _ (Just _) _ = Refl
forgetSReplaceSizeSub4With (SRepl4 _ _ _ _ _ _) _ Nothing Refl = Refl

-- | Shift a deferred replacement-equality proof under one local binder.
forgetSUnderBinder4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) ->
    forgetRepl4 s :~: r ->
    forgetRepl4 (sunderBinder4 s) :~: shiftRepl4 Zero r
forgetSUnderBinder4With s _ Refl = forgetSUnderBinder4 s

-- | Substitute a bounded generic replacement at a finite cutoff.
ssubstTm4 :: forall {tag} {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> SRepl4 tag (Bounds d n) -> STm4 tag (Bounds (Succ d) (Succ n)) -> STm4 tag (Bounds d n)
ssubstTm4 _ t s (SDVarTy x) = sreplaceTy4 s (thickFin t x)
ssubstTm4 c _ s (SDVarCo x) = sreplaceCo4 s (thickFin c x)
ssubstTm4 c _ s (SDVarRCo x) = sreplaceRCo4 s (thickFin c x)
ssubstTm4 _ t s (SDVarE x) = sreplaceE4 s (thickFin t x)
ssubstTm4 c _ s (SDVarSizeOrd x) = sreplaceSizeOrd4 s (thickFin c x)
ssubstTm4 c _ s (SDVarSizeSub x) = sreplaceSizeSub4 s (thickFin c x)
ssubstTm4 c t s (SDCon tag args) = SDCon tag (ssubstArgs4 c t s args)

-- | 'ssubstTm4' on a generic term list.
ssubstTms4 :: forall {tag} {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> SRepl4 tag (Bounds d n) -> List (STm4 tag (Bounds (Succ d) (Succ n))) -> List (STm4 tag (Bounds d n))
ssubstTms4 _ _ _ [] = []
ssubstTms4 c t s (x : xs) = ssubstTm4 c t s x : ssubstTms4 c t s xs

-- | 'ssubstTm4' on one generic field.
ssubstArg4 :: forall {tag} {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> SRepl4 tag (Bounds d n) -> SArg4 tag (Bounds (Succ d) (Succ n)) -> SArg4 tag (Bounds d n)
ssubstArg4 c t s (SAOne x) = SAOne (ssubstTm4 c t s x)
ssubstArg4 c t s (SAMany xs) = SAMany (ssubstTms4 c t s xs)
ssubstArg4 c t s (SAUnder a) = SAUnder (ssubstArg4 (FS c) (FS t) (sunderBinder4 s) a)

-- | 'ssubstArg4' on a generic field list.
ssubstArgs4 :: forall {tag} {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> SRepl4 tag (Bounds d n) -> List (SArg4 tag (Bounds (Succ d) (Succ n))) -> List (SArg4 tag (Bounds d n))
ssubstArgs4 _ _ _ [] = []
ssubstArgs4 c t s (a : as) = ssubstArg4 c t s a : ssubstArgs4 c t s as

-- | Bounded generic substitution commutes with forgetting bounds (lazy in binder shifts).
forgetSSubstTm4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) ->
    forgetRepl4 s :~: r ->
    foreach (v :: STm4 tag (Bounds (Succ d) (Succ n))) ->
    forgetTm4 (ssubstTm4 c t s v) :~: substTm4 (finToNat t) r (forgetTm4 v)
forgetSSubstTm4With _ t Refl s r eqS (SDVarTy x) = case forgetThick t x of
    Refl -> forgetSReplaceTy4With s r (thickFin t x) eqS
forgetSSubstTm4With c _ Refl s r eqS (SDVarCo x) = case forgetThick c x of
    Refl -> forgetSReplaceCo4With s r (thickFin c x) eqS
forgetSSubstTm4With c _ Refl s r eqS (SDVarRCo x) = case forgetThick c x of
    Refl -> forgetSReplaceRCo4With s r (thickFin c x) eqS
forgetSSubstTm4With _ t Refl s r eqS (SDVarE x) = case forgetThick t x of
    Refl -> forgetSReplaceE4With s r (thickFin t x) eqS
forgetSSubstTm4With c _ Refl s r eqS (SDVarSizeOrd x) = case forgetThick c x of
    Refl -> forgetSReplaceSizeOrd4With s r (thickFin c x) eqS
forgetSSubstTm4With c _ Refl s r eqS (SDVarSizeSub x) = case forgetThick c x of
    Refl -> forgetSReplaceSizeSub4With s r (thickFin c x) eqS
forgetSSubstTm4With c t Refl s r eqS (SDCon _ args) = case forgetSSubstArgs4With c t Refl s r eqS args of Refl -> Refl

-- | 'forgetSSubstTm4With' on a generic term list.
forgetSSubstTms4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) ->
    forgetRepl4 s :~: r ->
    foreach (vs :: List (STm4 tag (Bounds (Succ d) (Succ n)))) ->
    forgetTms4 (ssubstTms4 c t s vs) :~: substTms4 (finToNat t) r (forgetTms4 vs)
forgetSSubstTms4With _ _ _ _ _ _ [] = Refl
forgetSSubstTms4With c t Refl s r eqS (v : vs) = case forgetSSubstTm4With c t Refl s r eqS v of
    Refl -> case forgetSSubstTms4With c t Refl s r eqS vs of Refl -> Refl

-- | 'forgetSSubstTm4With' on one generic field.
forgetSSubstArg4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) ->
    forgetRepl4 s :~: r ->
    foreach (a :: SArg4 tag (Bounds (Succ d) (Succ n))) ->
    forgetArg4 (ssubstArg4 c t s a) :~: substArg4 (finToNat t) r (forgetArg4 a)
forgetSSubstArg4With c t Refl s r eqS (SAOne x) = case forgetSSubstTm4With c t Refl s r eqS x of Refl -> Refl
forgetSSubstArg4With c t Refl s r eqS (SAMany xs) = case forgetSSubstTms4With c t Refl s r eqS xs of Refl -> Refl
forgetSSubstArg4With c t Refl s r eqS (SAUnder a) =
    case forgetSSubstArg4With (FS c) (FS t) Refl (sunderBinder4 s) (shiftRepl4 Zero r) (forgetSUnderBinder4With s r eqS) a of
        Refl -> Refl

-- | 'forgetSSubstArg4With' on a generic field list.
forgetSSubstArgs4With ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (s :: SRepl4 tag (Bounds d n)) (r :: Repl4 tag) ->
    forgetRepl4 s :~: r ->
    foreach (as :: List (SArg4 tag (Bounds (Succ d) (Succ n)))) ->
    forgetArgs4 (ssubstArgs4 c t s as) :~: substArgs4 (finToNat t) r (forgetArgs4 as)
forgetSSubstArgs4With _ _ _ _ _ _ [] = Refl
forgetSSubstArgs4With c t Refl s r eqS (a : as) = case forgetSSubstArg4With c t Refl s r eqS a of
    Refl -> case forgetSSubstArgs4With c t Refl s r eqS as of Refl -> Refl

-- | Bounded generic substitution commutes with forgetting bounds.
forgetSSubstTm4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (s :: SRepl4 tag (Bounds d n)) (v :: STm4 tag (Bounds (Succ d) (Succ n))) ->
    forgetTm4 (ssubstTm4 c t s v) :~: substTm4 (finToNat t) (forgetRepl4 s) (forgetTm4 v)
forgetSSubstTm4 c t eq s v = forgetSSubstTm4With c t eq s (forgetRepl4 s) Refl v

-- | 'forgetSSubstTm4' on a generic term list.
forgetSSubstTms4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (s :: SRepl4 tag (Bounds d n)) (vs :: List (STm4 tag (Bounds (Succ d) (Succ n)))) ->
    forgetTms4 (ssubstTms4 c t s vs) :~: substTms4 (finToNat t) (forgetRepl4 s) (forgetTms4 vs)
forgetSSubstTms4 c t eq s vs = forgetSSubstTms4With c t eq s (forgetRepl4 s) Refl vs

-- | 'forgetSSubstTm4' on one generic field.
forgetSSubstArg4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (s :: SRepl4 tag (Bounds d n)) (a :: SArg4 tag (Bounds (Succ d) (Succ n))) ->
    forgetArg4 (ssubstArg4 c t s a) :~: substArg4 (finToNat t) (forgetRepl4 s) (forgetArg4 a)
forgetSSubstArg4 c t eq s a = forgetSSubstArg4With c t eq s (forgetRepl4 s) Refl a

-- | 'forgetSSubstArg4' on a generic field list.
forgetSSubstArgs4 ::
    forall {tag} {d :: Nat} {n :: Nat}.
    foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) ->
    finToNat c :~: finToNat t ->
    foreach (s :: SRepl4 tag (Bounds d n)) (as :: List (SArg4 tag (Bounds (Succ d) (Succ n)))) ->
    forgetArgs4 (ssubstArgs4 c t s as) :~: substArgs4 (finToNat t) (forgetRepl4 s) (forgetArgs4 as)
forgetSSubstArgs4 c t eq s as = forgetSSubstArgs4With c t eq s (forgetRepl4 s) Refl as

-- | Force a finite variable up to its outermost binder.
positionSize :: forall {n :: Nat}. Fin n -> Int
positionSize FZ = 1
positionSize (FS i) = 1 + positionSize i

-- | Force every node and finite position in a scoped generic term.
ssizeTm4 :: forall {tag} {s :: Scope}. STm4 tag s -> Int
ssizeTm4 (SDVarTy i) = 1 + positionSize i
ssizeTm4 (SDVarCo i) = 1 + positionSize i
ssizeTm4 (SDVarRCo i) = 1 + positionSize i
ssizeTm4 (SDVarE i) = 1 + positionSize i
ssizeTm4 (SDVarSizeOrd i) = 1 + positionSize i
ssizeTm4 (SDVarSizeSub i) = 1 + positionSize i
ssizeTm4 (SDCon _ args) = 1 + ssizeArgs4 args

-- | Force every term in a scoped generic term list.
ssizeTms4 :: forall {tag} {s :: Scope}. List (STm4 tag s) -> Int
ssizeTms4 [] = 1
ssizeTms4 (t : ts) = 1 + ssizeTm4 t + ssizeTms4 ts

-- | Force one scoped generic field.
ssizeArg4 :: forall {tag} {s :: Scope}. SArg4 tag s -> Int
ssizeArg4 (SAOne t) = ssizeTm4 t
ssizeArg4 (SAMany ts) = ssizeTms4 ts
ssizeArg4 (SAUnder a) = ssizeArg4 a

-- | Force a scoped generic field list.
ssizeArgs4 :: forall {tag} {s :: Scope}. List (SArg4 tag s) -> Int
ssizeArgs4 [] = 1
ssizeArgs4 (a : as) = ssizeArg4 a + ssizeArgs4 as
