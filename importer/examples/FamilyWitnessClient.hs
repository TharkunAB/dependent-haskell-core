{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

module FamilyWitnessClient where

import Data.Proxy (Proxy)
import Data.Type.Equality ((:~:) (Refl))
import FamilyWitnesses (Agree)

hiddenAbstract :: Proxy a -> Agree a :~: a
hiddenAbstract _ = Refl

hiddenBool :: Agree Bool :~: Bool
hiddenBool = Refl
