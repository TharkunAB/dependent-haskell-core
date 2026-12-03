{-# LANGUAGE CPP, DataKinds, ExplicitForAll, TypeFamilies, TypeOperators #-}
module FamilyCounterexamples where

import Data.Proxy (Proxy)
import Data.Type.Equality ((:~:)(Refl))
import FamilyWitnesses

#ifdef CONFLICT
type instance Open [Bool] = Other
#else
type family Opaque a

badVariable :: Proxy a -> Pick a :~: Other
badVariable _ = Refl

badFamily :: Proxy a -> Pick (Opaque a) :~: Other
badFamily _ = Refl
#endif
