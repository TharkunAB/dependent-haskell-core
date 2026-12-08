{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Instantiate raw declaration parameters in a finite target scope.

Structural instantiation proves once generically on 'Tm4' / 'STm4' and
transports through "DHCore.Dep.Indexed.View". See Note [Scope-indexed Desc
transport] in "DHCore.Dep.Indexed.Desc".
-}
module DHCore.Dep.Indexed.Params (
    Prefix (..),
    AtDepth (..),
    atDepth,
    parameter,
    reverseArguments,
    reverseInto,
    instantiateK,
    instantiateKCo,
    instantiateTy,
    instantiateCo,
    instantiateRCo,
    instantiateRArg,
    instantiateE,
    instantiateTys,
    instantiateCos,
    instantiateRArgs,
    instantiateEs,
) where

import DHCore.Dep.Desc (Arg4 (..), Tm4 (..), VarSort (..))
import DHCore.Dep.Indexed
import DHCore.Dep.Indexed.Desc (
    SArg4 (..),
    SArgImage4 (..),
    SArgsImage4 (..),
    SImage4 (..),
    SImages4 (..),
    STm4 (..),
 )
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.Indexed.Reflect (UnitAt (..), forgetUnreflect, unitAt, unreflect (..))
import DHCore.Dep.Indexed.View (
    forgetToSDescE,
    forgetToSDescTy,
    liftImageCo,
    liftImageCos,
    liftImageE,
    liftImageEs,
    liftImageK,
    liftImageKCo,
    liftImageRArg,
    liftImageRArgs,
    liftImageRCo,
    liftImageTy,
    liftImageTys,
    toSDescE (..),
    toSDescTy (..),
 )
import DHCore.Dep.Params (argCoTyArgs (..), shiftTyArgs (..))
import DHCore.Dep.Sig (Is (..))
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Syntax.Desc (
    SynTag (..),
    substParamsArg4 (..),
    substParamsArgs4 (..),
    substParamsTm4 (..),
    substParamsTms4 (..),
    toDescCo (..),
    toDescCos (..),
    toDescE (..),
    toDescEs (..),
    toDescK (..),
    toDescKCo (..),
    toDescRArg (..),
    toDescRArgs (..),
    toDescRCo (..),
    toDescTy (..),
    toDescTys (..),
 )
import DHCore.Dep.Syntax.DescLaws (
    toSubstParamsDCo,
    toSubstParamsDCos,
    toSubstParamsDE,
    toSubstParamsDEs,
    toSubstParamsDK,
    toSubstParamsDKCo,
    toSubstParamsDRArg,
    toSubstParamsDRArgs,
    toSubstParamsDRCo,
    toSubstParamsDTy,
    toSubstParamsDTys,
 )
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Instantiating a declaration in a finite scope]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Type and expression variables select from the argument list. An index
past its end selects the closed default used by the raw operation.
A coercion variable can refer only to a binder inside the declaration:
the argument list has only type entries, so an outside coercion
variable reads the closed default.
Each binder extends the target telescope and the local prefix together.
The image includes the equation with the raw result. In particular,
looking up an arbitrary raw declaration cannot introduce a free variable.
-}

-- | The local binders that have been entered since the declaration root.
data Prefix d c where
    Root :: Prefix Zero c
    Under :: Prefix d c -> Prefix (Succ d) (Succ c)

-- | Locate a local coercion variable, or establish that it is outside.
data AtDepth d c x where
    Within :: Is (i :: Fin c) -> finToNat i :~: x -> R.ltNat x d :~: True -> AtDepth d c x
    Outside :: R.ltNat x d :~: False -> AtDepth d c x

-- | Test whether a coercion variable lies within the local declaration prefix.
atDepth :: forall {d :: Nat} {c :: Nat}. Prefix d c -> foreach (x :: Nat) -> AtDepth d c x
atDepth Root _ = Outside Refl
atDepth (Under _) Zero = Within (Is FZ) Refl Refl
atDepth (Under p) (Succ x) = case atDepth p x of
    Within (Is i) Refl Refl -> Within (Is (FS i)) Refl Refl
    Outside Refl -> Outside Refl

-- | A parameter lookup returns an existing finite argument or the closed default.
parameter :: forall {c :: Nat} {n :: Nat}. foreach (ts :: List (Ty (Bounds c n))) (x :: Nat) -> ImageTy (Bounds c n) (R.argTy (R.argAt (R.tyArgs (forgetTys ts)) x))
parameter [] _ = case unitAt of UnitAt t Refl -> ImageTy (Is t) Refl
parameter (t : _) Zero = ImageTy (Is t) Refl
parameter (_ : ts) (Succ x) = parameter ts x

-- | Reverse the telescope arguments while keeping their raw equation.
reverseArguments :: forall {c :: Nat} {n :: Nat}. foreach (ts :: List (Ty (Bounds c n))) -> ImageTys (Bounds c n) (R.revTys (forgetTys ts))
reverseArguments ts = reverseInto ts []

-- | Tail-recursive accumulator for 'reverseArguments'.
reverseInto :: forall {c :: Nat} {n :: Nat}. foreach (ts :: List (Ty (Bounds c n))) (acc :: List (Ty (Bounds c n))) -> ImageTys (Bounds c n) (R.revAppendTys (forgetTys ts) (forgetTys acc))
reverseInto [] acc = ImageTys (Is acc) Refl
reverseInto (t : ts) acc = reverseInto ts (t : acc)

-- | Instantiate a generic raw term in finite scope @Bounds c n@.
sinstantiateTm4 ::
    forall {c :: Nat} {n :: Nat}.
    foreach (d :: Nat) ->
    Prefix d c ->
    foreach (ts :: List (Ty (Bounds c n))) (raw :: Tm4 SynTag) ->
    SImage4 (Bounds c n) (substParamsTm4 d (R.tyArgs (forgetTys ts)) raw)
sinstantiateTm4 _ _ ts (DVar VTy x) = case parameter ts x of
    ImageTy (Is t) Refl -> case forgetToSDescTy t of
        Refl -> SImage4 (toSDescTy t) Refl
sinstantiateTm4 _ _ ts (DVar VEx x) = case parameter ts x of
    ImageTy (Is t) Refl -> case forgetUnreflect t of
        Refl -> case forgetToSDescE (unreflect t) of
            Refl -> SImage4 (toSDescE (unreflect t)) Refl
sinstantiateTm4 _ p ts (DVar VCo x) = case atDepth p x of
    Within (Is i) Refl Refl -> SImage4 (SDVarCo i) Refl
    Outside Refl -> case argCoTyArgs (forgetTys ts) x of
        Refl -> case unitAt of
            UnitAt t Refl -> case forgetToSDescTy t of
                Refl -> SImage4 (SDCon SCoRefl (SAOne (toSDescTy t) : [])) Refl
sinstantiateTm4 _ p ts (DVar VRCo x) = case atDepth p x of
    Within (Is i) Refl Refl -> SImage4 (SDVarRCo i) Refl
    Outside Refl -> case argCoTyArgs (forgetTys ts) x of
        Refl -> case unitAt of
            UnitAt t Refl -> case forgetToSDescTy t of
                Refl -> SImage4 (SDCon SRCoSub (SAOne (SDCon SCoRefl (SAOne (toSDescTy t) : [])) : [])) Refl
sinstantiateTm4 _ p _ (DVar VSizeOrd x) = case atDepth p x of
    Within (Is i) Refl Refl -> SImage4 (SDVarSizeOrd i) Refl
    Outside Refl -> SImage4 (SDCon (SSOrdReflLe R.SortSize) (SAOne (SDCon STSize0 []) : [])) Refl
sinstantiateTm4 _ p _ (DVar VSizeSub x) = case atDepth p x of
    Within (Is i) Refl Refl -> SImage4 (SDVarSizeSub i) Refl
    Outside Refl -> SImage4 (SDCon SSubRefl (SAOne (SDCon STSize []) : [])) Refl
sinstantiateTm4 d p ts (DCon tag args) = case sinstantiateArgs4 d p ts args of
    SArgsImage4 sargs Refl -> SImage4 (SDCon tag sargs) Refl

-- | Instantiate a generic raw term list in finite scope @Bounds c n@.
sinstantiateTms4 ::
    forall {c :: Nat} {n :: Nat}.
    foreach (d :: Nat) ->
    Prefix d c ->
    foreach (ts :: List (Ty (Bounds c n))) (raw :: List (Tm4 SynTag)) ->
    SImages4 (Bounds c n) (substParamsTms4 d (R.tyArgs (forgetTys ts)) raw)
sinstantiateTms4 _ _ _ [] = SImages4 [] Refl
sinstantiateTms4 d p ts (t : us) = case sinstantiateTm4 d p ts t of
    SImage4 y Refl -> case sinstantiateTms4 d p ts us of
        SImages4 ys Refl -> SImages4 (y : ys) Refl

-- | Instantiate one generic raw field in finite scope @Bounds c n@.
sinstantiateArg4 ::
    forall {c :: Nat} {n :: Nat}.
    foreach (d :: Nat) ->
    Prefix d c ->
    foreach (ts :: List (Ty (Bounds c n))) (raw :: Arg4 SynTag) ->
    SArgImage4 (Bounds c n) (substParamsArg4 d (R.tyArgs (forgetTys ts)) raw)
sinstantiateArg4 d p ts (AOne t) = case sinstantiateTm4 d p ts t of
    SImage4 y Refl -> SArgImage4 (SAOne y) Refl
sinstantiateArg4 d p ts (AMany us) = case sinstantiateTms4 d p ts us of
    SImages4 ys Refl -> SArgImage4 (SAMany ys) Refl
sinstantiateArg4 d p ts (AUnder a) =
    case O.forgetShiftTys FZ FZ Refl ts of
        Refl -> case shiftTyArgs Zero (forgetTys ts) of
            Refl -> case sinstantiateArg4 (Succ d) (Under p) (TVar FZ : O.shiftTys FZ FZ ts) a of
                SArgImage4 sa Refl -> SArgImage4 (SAUnder sa) Refl

-- | Instantiate a generic raw field list in finite scope @Bounds c n@.
sinstantiateArgs4 ::
    forall {c :: Nat} {n :: Nat}.
    foreach (d :: Nat) ->
    Prefix d c ->
    foreach (ts :: List (Ty (Bounds c n))) (raw :: List (Arg4 SynTag)) ->
    SArgsImage4 (Bounds c n) (substParamsArgs4 d (R.tyArgs (forgetTys ts)) raw)
sinstantiateArgs4 _ _ _ [] = SArgsImage4 [] Refl
sinstantiateArgs4 d p ts (a : as) = case sinstantiateArg4 d p ts a of
    SArgImage4 sa Refl -> case sinstantiateArgs4 d p ts as of
        SArgsImage4 sas Refl -> SArgsImage4 (sa : sas) Refl

-- | Instantiate 'R.Kind' while preserving its raw parameter equation.
instantiateK :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: R.Kind) -> ImageK (Bounds c n) (R.substParamsKindD d (R.tyArgs (forgetTys ts)) raw)
instantiateK d p ts raw =
    case toSubstParamsDK d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageK (R.substParamsKindD d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTm4 d p ts (toDescK raw))

-- | Instantiate 'R.KCo' while preserving its raw parameter equation.
instantiateKCo :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: R.KCo) -> ImageKCo (Bounds c n) (R.substParamsKCoD d (R.tyArgs (forgetTys ts)) raw)
instantiateKCo d p ts raw =
    case toSubstParamsDKCo d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageKCo (R.substParamsKCoD d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTm4 d p ts (toDescKCo raw))

-- | Instantiate 'R.Ty' while preserving its raw parameter equation.
instantiateTy :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: R.Ty) -> ImageTy (Bounds c n) (R.substParamsD d (R.tyArgs (forgetTys ts)) raw)
instantiateTy d p ts raw =
    case toSubstParamsDTy d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageTy (R.substParamsD d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTm4 d p ts (toDescTy raw))

-- | Instantiate 'R.Co' while preserving its raw parameter equation.
instantiateCo :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: R.Co) -> ImageCo (Bounds c n) (R.substParamsCoD d (R.tyArgs (forgetTys ts)) raw)
instantiateCo d p ts raw =
    case toSubstParamsDCo d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageCo (R.substParamsCoD d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTm4 d p ts (toDescCo raw))

-- | Instantiate 'R.RCo' while preserving its raw parameter equation.
instantiateRCo :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: R.RCo) -> ImageRCo (Bounds c n) (R.substParamsRCoD d (R.tyArgs (forgetTys ts)) raw)
instantiateRCo d p ts raw =
    case toSubstParamsDRCo d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageRCo (R.substParamsRCoD d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTm4 d p ts (toDescRCo raw))

-- | Instantiate 'R.RArg' while preserving its raw parameter equation.
instantiateRArg :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: R.RArg) -> ImageRArg (Bounds c n) (R.substParamsRArgD d (R.tyArgs (forgetTys ts)) raw)
instantiateRArg d p ts raw =
    case toSubstParamsDRArg d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageRArg (R.substParamsRArgD d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTm4 d p ts (toDescRArg raw))

-- | Instantiate 'R.Expr' while preserving its raw parameter equation.
instantiateE :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: R.Expr) -> ImageE (Bounds c n) (R.substParamsED d (R.tyArgs (forgetTys ts)) raw)
instantiateE d p ts raw =
    case toSubstParamsDE d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageE (R.substParamsED d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTm4 d p ts (toDescE raw))

-- | Instantiate 'List R.Ty' while preserving its raw parameter equation.
instantiateTys :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: List R.Ty) -> ImageTys (Bounds c n) (R.substParamsListD d (R.tyArgs (forgetTys ts)) raw)
instantiateTys d p ts raw =
    case toSubstParamsDTys d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageTys (R.substParamsListD d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTms4 d p ts (toDescTys raw))

-- | Instantiate 'List R.Co' while preserving its raw parameter equation.
instantiateCos :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: List R.Co) -> ImageCos (Bounds c n) (R.substParamsCosD d (R.tyArgs (forgetTys ts)) raw)
instantiateCos d p ts raw =
    case toSubstParamsDCos d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageCos (R.substParamsCosD d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTms4 d p ts (toDescCos raw))

-- | Instantiate 'List R.RArg' while preserving its raw parameter equation.
instantiateRArgs :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: List R.RArg) -> ImageRArgs (Bounds c n) (R.substParamsRArgsD d (R.tyArgs (forgetTys ts)) raw)
instantiateRArgs d p ts raw =
    case toSubstParamsDRArgs d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageRArgs (R.substParamsRArgsD d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTms4 d p ts (toDescRArgs raw))

-- | Instantiate 'List R.Expr' while preserving its raw parameter equation.
instantiateEs :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: List R.Expr) -> ImageEs (Bounds c n) (R.substParamsEsD d (R.tyArgs (forgetTys ts)) raw)
instantiateEs d p ts raw =
    case toSubstParamsDEs d (R.tyArgs (forgetTys ts)) raw of
        Refl -> liftImageEs (R.substParamsEsD d (R.tyArgs (forgetTys ts)) raw) (sinstantiateTms4 d p ts (toDescEs raw))
