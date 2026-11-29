{-# LANGUAGE DependentTypes #-}

{- | GADT Core with an alternative that is impossible, but where no single
equation has a contradiction: the equations @S Z ~ S x@ and @S (S Z) ~ S x@
have no common solution. GHC keeps the alternative with a pattern-match
failure. check.sh drops it (the @omit@ mode of the driver), as GHC drops the
alternatives that it proves impossible. The importer cannot build the
contradiction from one equation variable, so the binding is outside the
subset.
-}
module DepReject where

data Nat = Z | S Nat

data W (a :: Nat) (b :: Nat) where
    MkW :: W (S x) (S x)

noW :: W (S Z) (S (S Z)) -> Bool
noW x = case x of {}
