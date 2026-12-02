{-# LANGUAGE DependentTypes #-}

{- | Omitted-alternative checking in @omit@ mode:

* 'noW' has two equations @S Z ~ S x@ and @S (S Z) ~ S x@ whose transitivity
  and decomposition yield @Z ~ S Z@, so multi-equation 'EAbsurd' construction
  proves it impossible and the kernel accepts it;
* 'badW' has @S Z ~ S x@ and @S Z ~ S x@, which is inhabited (@MkW@), so
  dropping its @patError@ alternative must be rejected with
  @omitted alternative without a contradictory equation@.
-}
module DepReject where

data Nat = Z | S Nat

data W (a :: Nat) (b :: Nat) where
    MkW :: W (S x) (S x)

noW :: W (S Z) (S (S Z)) -> Bool
noW x = case x of {}

badW :: W (S Z) (S Z) -> Bool
badW x = case x of {}
