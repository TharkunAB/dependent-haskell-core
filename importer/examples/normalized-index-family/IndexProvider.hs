{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

module IndexProvider where

import Data.Kind (Constraint, Type)
import Data.Type.Equality ((:~:) (..))
import Data.Void (Void)

data Form = Bit Bool | And Form Form | Or Form Form | Imp Form Form
data Ops
data Alternate
data Missing

type SameCarrier = Form
type SameOps = Ops

type Top :: forall a. Type -> a
type family Top tag
type instance Top @Form Ops = 'Bit 'True

type instance Top @Form Alternate = 'Bit 'False

type ExpectedTop = 'Bit 'True

{-# OPAQUE providerTop #-}
providerTop :: Top @Form Ops :~: ExpectedTop
providerTop = Refl

type Bot :: forall a. Type -> a
type family Bot tag
type instance Bot @Form Ops = 'Bit 'False

type Meet :: forall a. Type -> a -> a -> a
type family Meet tag x y
type instance Meet @Form Ops x y = 'And x y

type Join :: forall a. Type -> a -> a -> a
type family Join tag x y
type instance Join @Form Ops x y = 'Or x y

type Imply :: forall a. Type -> a -> a -> a
type family Imply tag x y
type instance Imply @Form Ops x y = 'Imp x y

type Denote :: Form -> Type
type family Denote f where
    Denote ('Bit 'True) = ()
    Denote ('Bit 'False) = Void
    Denote ('And x y) = (Denote x, Denote y)
    Denote ('Or x y) = Either (Denote x) (Denote y)
    Denote ('Imp x y) = Denote x -> Denote y

data Param a = Param a

type IndexedParam :: forall a. Type -> a
type family IndexedParam tag
type instance IndexedParam @(Param Bool) Ops = 'Param 'True

type Indirect :: forall a. Type -> a -> a
type family Indirect tag x
type instance Indirect @Form Ops x = Imply Ops x ('Bit 'False)

type Overlap :: forall a. Type -> a -> a
type family Overlap tag x
type instance Overlap @Form Ops x = 'Imp x ('Bit 'False)
type instance Overlap @Form tag x = 'Imp x ('Bit 'False)

type Generic :: forall a. Type -> a -> a
type family Generic tag x
type instance Generic Ops x = x

type Nested :: forall a. Type -> a -> a
type family Nested tag x
type instance Nested @Form Ops x = 'Imp ('And ('Bit 'True) x) ('Bit 'False)

type Duplicate :: forall a. Type -> a -> a
type family Duplicate tag x
type instance Duplicate @Form Ops x = 'And x x

type Unused :: forall a. Type -> a -> a
type family Unused tag x
type instance Unused @Form Ops unused = 'Bit 'False

class Flag where
    flagOne :: Bool
    flagTwo :: Bool

type Predicated :: forall a. Constraint -> a
type family Predicated tag
type instance Predicated @Form Flag = 'Bit 'True
