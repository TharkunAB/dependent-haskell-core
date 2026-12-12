{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

module IndexClient where

import Data.Kind (Type)
import Data.Proxy (Proxy (..))
import Data.Type.Equality ((:~:) (..))
import IndexProvider
import qualified IndexTwin as Twin

checkTop :: Top @Form Ops :~: 'Bit 'True
checkTop = Refl

checkOther :: Top @Form Alternate :~: 'Bit 'False
checkOther = Refl

checkBot :: Bot @Form Ops :~: 'Bit 'False
checkBot = Refl

checkMeet :: forall (x :: Form) (y :: Form). Meet Ops x y :~: 'And x y
checkMeet = Refl

checkJoin :: forall (x :: Form) (y :: Form). Join Ops x y :~: 'Or x y
checkJoin = Refl

checkImp :: forall (x :: Form) (y :: Form). Imply Ops x y :~: 'Imp x y
checkImp = Refl

checkNested :: forall (x :: Form). Imply Ops (Meet Ops x x) (Top @Form Ops) :~: 'Imp ('And x x) ('Bit 'True)
checkNested = Refl

checkLifted :: Denote (Top @Form Ops) :~: ()
checkLifted = Refl

stuckOpen :: forall (tag :: Type). Proxy (Top @Form tag)
stuckOpen = Proxy

stuckAbsent :: Proxy (Top @Form Missing)
stuckAbsent = Proxy

stuckTwin :: Proxy (Top @Form Twin.Ops)
stuckTwin = Proxy

paramCarrier :: IndexedParam @(Param Bool) Ops :~: 'Param 'True
paramCarrier = Refl

nestedFamilyRhs :: forall (x :: Form). Indirect Ops x :~: 'Imp x ('Bit 'False)
nestedFamilyRhs = Refl

compatibleOverlap :: forall (x :: Form). Overlap Ops x :~: 'Imp x ('Bit 'False)
compatibleOverlap = Refl

abstractCarrier :: forall a (x :: a). Generic Ops x :~: x
abstractCarrier = Refl

checkSynonym :: Top @SameCarrier SameOps :~: 'Bit 'True
checkSynonym = Refl

checkNestedRhs :: forall (x :: Form). Nested Ops x :~: 'Imp ('And ('Bit 'True) x) ('Bit 'False)
checkNestedRhs = Refl

checkCaptureCong :: forall (x :: Form) (y :: Form). x :~: y -> Meet Ops x x :~: Meet Ops y x
checkCaptureCong Refl = Refl

nonlinearRhs :: forall (x :: Form). Duplicate Ops x :~: 'And x x
nonlinearRhs = Refl

unusedCapture :: forall (x :: Form). Unused Ops x :~: 'Bit 'False
unusedCapture = Refl

classDiscriminator :: Predicated @Form Flag :~: 'Bit 'True
classDiscriminator = Refl
