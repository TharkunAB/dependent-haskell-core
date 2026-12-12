{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

module FamilyWitnesses where

import Data.Kind (Constraint, Type)
import Data.Proxy (Proxy)
import Data.Type.Equality ((:~:) (Refl))

data BoolObj (a :: Bool) (b :: Bool) = BoolObj

data HaskObj (a :: Type) (b :: Type) = HaskObj
data Opp (hom :: k -> k -> Type) (a :: k) (b :: k) = Opp (hom b a)
data Dict (c :: Constraint) where Dict :: (c) => Dict c

type family CatObj (hom :: k -> k -> Type) (a :: k) :: Constraint
type instance CatObj BoolObj a = ()
type instance CatObj HaskObj a = ()
type instance CatObj (Opp hom) a = CatObj hom a

-- | A distinct, well-kinded RHS for the forged CatObj equation.
class DifferentObject (a :: Type)

haskObject :: forall (a :: Type). Proxy a -> Dict (CatObj HaskObj a)
haskObject _ = Dict

oppObject :: forall k (hom :: k -> k -> Type) (a :: k). Proxy hom -> Proxy a -> Dict (CatObj hom a) -> Dict (CatObj (Opp hom) a)
oppObject _ _ Dict = Dict

oppAtType :: forall (hom :: Type -> Type -> Type) (a :: Type). Proxy hom -> Proxy a -> Dict (CatObj hom a) -> Dict (CatObj (Opp hom) a)
oppAtType _ _ Dict = Dict

data Whole = Whole
data Other = Other

type family Pick a where
    Pick Bool = Whole
    Pick a = Other

first :: Pick Bool :~: Whole
first = Refl

later :: Proxy a -> Pick (Maybe a) :~: Other
later _ = Refl

type family Agree a where
    Agree Bool = Bool
    Agree a = a

compatible :: Proxy a -> Agree a :~: a
compatible _ = Refl

compatibleBool :: Agree Bool :~: Bool
compatibleBool = Refl

type family Open a
type instance Open [a] = a
type instance Open [Whole] = Whole

openCompatible :: Open [Whole] :~: Whole
openCompatible = Refl
