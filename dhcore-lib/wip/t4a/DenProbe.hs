{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
module T where
import Data.Nat.Dependent (Nat (..))
import Data.Transformer.Number.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))

mulQDen :: foreach (x :: Z) -> foreach (y :: Z) -> foreach (m :: Nat) -> foreach (n :: Nat) -> mulQ (MkQ x m) (MkQ y n) :~: MkQ (mulZ x y) (denMinusOne m n)
mulQDen x y m n = Refl

mulQUnit :: foreach (x :: Z) -> foreach (y :: Z) -> mulQ (MkQ x Zero) (MkQ y Zero) :~: MkQ (mulZ x y) Zero
mulQUnit x y = mulQDen x y Zero Zero
