{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

-- | Downstream reducing client of 'DepFormAUp' (uses 'SlotEq' of 'plus', 'SelTyCon', and 'RCoCon').
module DepFormADown (
    DownBoxR (..),
    reducePlusTag,
    reducePlusFam,
    reducePlusFamN,
    reduceDownBox,
    selPlusTag,
    coercePairDown,
    coercePhantDown,
    usePrivBoxDown,
) where

import Data.Coerce (coerce)
import Data.Type.Equality ((:~:) (..))
import DepFormAUp (
    IdA (..),
    Nat (..),
    PhantPair (..),
    PlusFam,
    PlusFamN,
    PlusPair (..),
    PlusTag (..),
    PrivBox (..),
    Tag (..),
    mkPrivBox,
    plus (..),
 )

data DownBoxR (n :: Nat) = MkDownBoxR (Tag (plus n Z))

reducePlusTag :: PlusTag (S Z) -> Tag (S Z)
reducePlusTag (MkPlusTag t) = t

reducePlusFam :: PlusFam Bool -> Tag (S Z)
reducePlusFam t = t

reducePlusFamN :: PlusFamN (S Z) -> Tag (S Z)
reducePlusFamN t = t

reduceDownBox :: DownBoxR (S Z) -> Tag (S Z)
reduceDownBox (MkDownBoxR t) = t

-- | Exercises 'SelTyCon' ('CoNth') index shifting over leading Form A slot parameters.
selPlusTag :: forall (m :: Nat) (n :: Nat). PlusTag m :~: PlusTag n -> m :~: n
selPlusTag Refl = Refl

-- | Cross-module 'RCoCon' with nominal Form A slot role.
coercePairDown :: PlusPair (IdA Nat) Z -> PlusPair Nat Z
coercePairDown = coerce

-- | Cross-module 'RCoCon' with phantom Form A slot role.
coercePhantDown :: PhantPair (IdA Nat) Z -> PhantPair Nat Z
coercePhantDown = coerce

-- | Uses exported 'mkPrivBox' whose type mentions unexported 'privInc'.
usePrivBoxDown :: PrivBox Z
usePrivBoxDown = mkPrivBox
