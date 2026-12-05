{-# LANGUAGE AllowAmbiguousTypes, DependentTypes, NoListTuplePuns #-}

module Client where

import Data.Type.Equality ((:~:) (Refl))
import Desc

shiftVarCase :: forall (s :: Sort) (c :: Nat) (x :: Nat). shiftTm c (Var s x) :~: Var s (shiftVar c x)
shiftVarCase = Refl

shiftConCase :: forall (c :: Nat) (b :: Tm STy). shiftTm c (Con OAll (ACons (Under (Here b)) ANil)) :~: Con OAll (ACons (Under (Here (shiftTm (S c) b))) ANil)
shiftConCase = Refl

substNil :: forall (c :: Nat) (r :: Repl). substArgs c r ANil :~: ANil
substNil = Refl

substUnder :: forall (c :: Nat) (r :: Repl) (b :: Tm STy). substArg c r (Under (Here b)) :~: Under (Here (substTm (S c) (shiftRepl Z r) b))
substUnder = Refl

pickTy :: forall (a :: Tm STy) (e :: Tm SE). pick STy ('Repl a e) :~: a
pickTy = Refl
