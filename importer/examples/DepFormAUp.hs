{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Upstream module for Form A (declarations over slots).
module DepFormAUp (
    Nat (..),
    Tag (..),
    Phantom (..),
    IdA (..),
    PlusTag (..),
    PlusWrap (..),
    PhantWrap (..),
    PlusPair (..),
    PhantPair (..),
    BothTag (..),
    PrivBox (..),
    PlusFam,
    PlusFamN,
    plus (..),
    foo (..),
    bar (..),
    useBefore,
    usePlusTag,
    coerceWrap,
    coercePhant,
    coercePlusPair,
    coercePhantPair,
    usePlusFam,
    usePlusFamN,
    mkPrivBox,
    useBothTag,
) where

import Data.Coerce (coerce)
import Data.Kind (Type)

data Nat = Z | S Nat

data Tag (n :: Nat) where
    MkTag :: forall (n :: Nat). Tag n

data Phantom (n :: Nat) = MkPhantom

newtype IdA a = MkIdA a

-- | Datatype over local transparent slot 'plus'.
data PlusTag (n :: Nat) = MkPlusTag (Tag (plus n Z))

-- | Newtype over local transparent slot 'plus' (nominal slot role).
newtype PlusWrap (n :: Nat) = MkPlusWrap (Tag (plus n Z))

-- | Newtype over local transparent slot 'plus' (phantom slot role).
newtype PhantWrap (n :: Nat) = MkPhantWrap (Phantom (plus n Z))

-- | Form A datatype with nominal slot role and representational type parameter.
data PlusPair (a :: Type) (n :: Nat) = MkPlusPair a (Tag (plus n Z))

-- | Form A datatype with phantom slot role and representational type parameter.
data PhantPair (a :: Type) (n :: Nat) = MkPhantPair a (Phantom (plus n Z))

-- | Closed type family over local transparent slot 'plus' (no captures).
type family PlusFam (a :: Type) :: Type where
    PlusFam Int = Tag (plus Z Z)
    PlusFam Bool = Tag (plus (S Z) Z)

-- | Closed type family over local transparent slot 'plus' (with capture).
type family PlusFamN (n :: Nat) :: Type where
    PlusFamN n = Tag (plus n Z)

-- | Binding written before 'plus' to test topological binding order.
useBefore :: PlusTag Z -> PlusTag Z
useBefore (MkPlusTag t) = MkPlusTag t

plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

-- | Private unexported function used by exported 'PrivBox'.
privInc :: Nat -> Nat
privInc n = S n

-- | Exported datatype over unexported slot 'privInc' (lazy EPS test).
data PrivBox (n :: Nat) = MkPrivBox (Tag (privInc n))

-- | Two independent slots for canonical slot order and reordering ABI checks.
foo :: Nat -> Nat
foo Z = Z
foo (S n) = S (S (foo n))

bar :: Nat -> Nat
bar Z = Z
bar (S n) = S (bar n)

data BothTag (n :: Nat) = MkBothTag (Tag (foo n)) (Tag (bar n))

usePlusTag :: PlusTag Z -> Tag Z
usePlusTag (MkPlusTag t) = t

coerceWrap :: PlusWrap Z -> Tag (plus Z Z)
coerceWrap = coerce

coercePhant :: PhantWrap Z -> Phantom (plus Z Z)
coercePhant = coerce

coercePlusPair :: PlusPair (IdA Nat) Z -> PlusPair Nat Z
coercePlusPair = coerce

coercePhantPair :: PhantPair (IdA Nat) Z -> PhantPair Nat Z
coercePhantPair = coerce

usePlusFam :: PlusFam Bool -> Tag (S Z)
usePlusFam t = t

usePlusFamN :: PlusFamN (S Z) -> Tag (S Z)
usePlusFamN t = t

mkPrivBox :: PrivBox Z
mkPrivBox = MkPrivBox (MkTag @(S Z))

useBothTag :: BothTag Z -> Tag Z
useBothTag (MkBothTag t _) = t
