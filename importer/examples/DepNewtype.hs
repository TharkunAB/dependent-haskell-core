{-# LANGUAGE DependentTypes #-}

{- | Newtypes and representational coercions in real GHC Core (slice 5):
newtype wrapping and unwrapping, partial application of a newtype
constructor, @Data.Coerce.coerce@ across arrows, polymorphic types,
dependent functions, parameterized datatypes, GADTs, phantom parameters,
chained eta-reduced newtypes, and a recursive newtype.
-}
module DepNewtype where

import Data.Coerce (coerce)
import Data.Kind (Type)

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

data Vec (a :: Type) (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a n -> Vec a (S n)

newtype Age = MkAge Nat

newtype Endo a = MkEndo (a -> a)

newtype TagW (n :: Nat) = MkTagW (Tag n)

newtype TagW2 (n :: Nat) = MkTagW2 (TagW n)

newtype Rec = MkRec (Rec -> Bool)

unAge :: Age -> Nat
unAge (MkAge n) = n

incNat :: Nat -> Nat
incNat n = S n

incAge :: Age -> Age
incAge (MkAge n) = MkAge (S n)

apply :: (a -> b) -> a -> b
apply f x = f x

wrapViaApply :: Nat -> Age
wrapViaApply = apply MkAge

succViaApply :: Nat
succViaApply = apply S Z

consViaApply :: Vec Bool (S Z)
consViaApply = apply (VCons True) VNil

ageTwo :: Age
ageTwo = incAge (MkAge (S Z))

unAgeTwo :: Nat
unAgeTwo = unAge ageTwo

appEndo :: Endo a -> a -> a
appEndo (MkEndo f) x = f x

endoInc :: Endo Nat
endoInc = MkEndo incNat

endoAge :: Endo Age
endoAge = coerce endoInc

endoTwo :: Nat
endoTwo = unAge (appEndo endoAge (MkAge (S Z)))

coerceFun :: (Nat -> Nat) -> (Age -> Age)
coerceFun = coerce

coerceFunOne :: Nat
coerceFunOne = unAge (coerceFun incNat (MkAge Z))

coerceVec :: forall (n :: Nat). Vec Age n -> Vec Nat n
coerceVec = coerce

headV :: forall a (n :: Nat). Vec a (S n) -> a
headV (VCons x _) = x

vecHeadAge :: Nat
vecHeadAge = headV (coerceVec (VCons (MkAge (S Z)) VNil))

coerceTag :: Tag Z -> Tag (S Z)
coerceTag = coerce

tagField :: forall (n :: Nat). Tag n -> Bool
tagField (MkTag b) = b

phantomTagVal :: Bool
phantomTagVal = tagField (coerceTag (MkTag True))

unTagW2 :: forall (n :: Nat). TagW2 n -> Bool
unTagW2 (MkTagW2 (MkTagW (MkTag b))) = b

coerceTagW2 :: TagW2 Z -> Tag (S Z)
coerceTagW2 = coerce

tagW2Val :: Bool
tagW2Val = tagField (coerceTagW2 (MkTagW2 (MkTagW (MkTag True))))

newtype WrapPoly a = MkWrapPoly (forall b. b -> a)

data Pair a b = MkPair a b

newtype DepRet a = MkDepRet (foreach (n :: Nat) -> Pair a (Tag n))

coerceWrapPoly :: WrapPoly Nat -> WrapPoly Age
coerceWrapPoly = coerce

polyZero :: forall a. a -> Nat
polyZero _ = Z

unWrapPoly :: WrapPoly a -> forall b. b -> a
unWrapPoly (MkWrapPoly f) = f

polyAgeVal :: Nat
polyAgeVal = unAge (unWrapPoly (coerceWrapPoly (MkWrapPoly polyZero)) True)

tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False

mkDepPair :: foreach (n :: Nat) -> Pair Nat (Tag n)
mkDepPair n = MkPair Z (tag n)

coerceDepRet :: DepRet Nat -> DepRet Age
coerceDepRet = coerce

unDepRet :: DepRet a -> foreach (n :: Nat) -> Pair a (Tag n)
unDepRet (MkDepRet f) = f

coerceDepFn :: (foreach (n :: Nat) -> Pair Nat (Tag n)) -> (foreach (n :: Nat) -> Pair Age (Tag n))
coerceDepFn f = unDepRet (coerceDepRet (MkDepRet f))

depFunVal :: Bool
depFunVal = case coerceDepFn mkDepPair (S Z) of
    MkPair _ (MkTag b) -> b

unRec :: Rec -> Rec -> Bool
unRec (MkRec f) = f

constRec :: Rec
constRec = MkRec (\_ -> True)

applyRec :: Bool
applyRec = unRec constRec constRec
