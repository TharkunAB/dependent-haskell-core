{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | SlotVal-only downstream client of 'DepFormAUp' (no reduction of 'plus', 'foo', or 'bar').
module DepFormAValOnly (
    DownBox (..),
    DownWrap (..),
    DownFam,
    idPlusTag,
    idPlusWrap,
    idPlusFamN,
    idPrivBox,
    idBothTag,
    idDownBox,
    unwrapDownWrap,
    idDownFam,
) where

import Data.Coerce (coerce)
import Data.Kind (Type)
import DepFormAUp (
    BothTag (..),
    Nat (..),
    PlusFamN,
    PlusTag (..),
    PlusWrap (..),
    PrivBox (..),
    Tag (..),
    plus,
 )

-- | Downstream datatype over upstream @--dep@ slot 'plus'.
data DownBox (n :: Nat) = MkDownBox (Tag (plus n Z))

-- | Downstream newtype over upstream @--dep@ slot 'plus'.
newtype DownWrap (n :: Nat) = MkDownWrap (Tag (plus n Z))

-- | Downstream closed type family over upstream @--dep@ slot 'plus'.
type family DownFam (n :: Nat) :: Type where
    DownFam n = Tag (plus n Z)

idPlusTag :: forall (n :: Nat). PlusTag n -> PlusTag n
idPlusTag (MkPlusTag t) = MkPlusTag t

idPlusWrap :: forall (n :: Nat). PlusWrap n -> PlusWrap n
idPlusWrap (MkPlusWrap t) = MkPlusWrap t

idPlusFamN :: forall (n :: Nat). PlusFamN n -> PlusFamN n
idPlusFamN t = t

idPrivBox :: forall (n :: Nat). PrivBox n -> PrivBox n
idPrivBox (MkPrivBox t) = MkPrivBox t

idBothTag :: forall (n :: Nat). BothTag n -> BothTag n
idBothTag (MkBothTag a b) = MkBothTag a b

idDownBox :: forall (n :: Nat). DownBox n -> DownBox n
idDownBox (MkDownBox t) = MkDownBox t

unwrapDownWrap :: forall (n :: Nat). DownWrap n -> Tag (plus n Z)
unwrapDownWrap = coerce

idDownFam :: forall (n :: Nat). DownFam n -> DownFam n
idDownFam t = t
