{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Real Dependent Core exercising Slice 6a: general kinds @KTy a@,
parameterized promoted constructors (@Maybe Nat@, @L Bool@), retained matches
on parameterized datatypes (including @DEFAULT@ expansion), newtype kinds
(@Age@), function kinds (@Nat -> Nat@), open @forall@ kinds (@forall (x :: a)@),
and promoted constructors with parameterized fields (@M = MkM (Maybe Nat)@).
-}
module DepParamIdx where

import Data.Type.Equality ((:~:) (..))

data Nat = Z | S Nat

data L a = Nil | Cons a (L a)

data M = MkM (Maybe Nat)

data P (m :: M) = MkP

-- | Previously outside the subset: 'M' has a parameterized field @Maybe Nat@.
inSubsetM :: foreach (m :: M) -> P m
inSubsetM _ = MkP

data RetM where
    MkRetM :: foreach (m :: M) -> RetM

-- | Previously outside the subset: retained constructor field of type 'M'.
useRetM :: RetM -> Bool
useRetM (MkRetM _) = True

data LTag (xs :: L Bool) = MkLTag Bool

-- | Retained match on a parameterized datatype @L Bool@.
tagList :: foreach (xs :: L Bool) -> LTag xs
tagList Nil = MkLTag True
tagList (Cons _ _) = MkLTag False

-- | Retained match with a @DEFAULT@ branch on @L Bool@.
tagListDefault :: foreach (xs :: L Bool) -> LTag xs
tagListDefault Nil = MkLTag True
tagListDefault _ = MkLTag False

-- | Evaluated closed calls on promoted parameterized constructors.
tagNil :: LTag Nil
tagNil = tagList Nil

tagCons :: LTag (Cons True Nil)
tagCons = tagList (Cons True Nil)

tagConsDefault :: LTag (Cons False Nil)
tagConsDefault = tagListDefault (Cons False Nil)

-- | Append on @L Bool@, used in types and terms.
appendB :: L Bool -> L Bool -> L Bool
appendB Nil ys = ys
appendB (Cons x xs) ys = Cons x (appendB xs ys)

-- | Proof by induction over a parameterized datatype @L Bool@.
appendNilR :: foreach (xs :: L Bool) -> appendB xs Nil :~: xs
appendNilR Nil = Refl
appendNilR (Cons x xs) = case appendNilR xs of
    Refl -> Refl

checkAppendNilR :: appendB (Cons True Nil) Nil :~: Cons True Nil
checkAppendNilR = appendNilR (Cons True Nil)

-- | Retained match on @Maybe Nat@ with @Just@ and @Nothing@.
data MTag (m :: Maybe Nat) = MkMTag Bool

tagMaybe :: foreach (m :: Maybe Nat) -> MTag m
tagMaybe Nothing = MkMTag False
tagMaybe (Just _) = MkMTag True

tagJustZ :: MTag (Just Z)
tagJustZ = tagMaybe (Just Z)

-- | Open @KTy a@ and @KTy (L a)@ in polymorphic @forall@ and retained functions.
constOpenKind :: forall a. forall (x :: a). a -> a
constOpenKind y = y

idOpenList :: forall a. forall (xs :: L a). L a -> L a
idOpenList ys = ys

-- | Newtype as a kind (@KTy Age@).
newtype Age = MkAge Nat

data AgeTag (a :: Age) = MkAgeTag Bool

tagAge :: forall (a :: Age). AgeTag a -> Bool
tagAge (MkAgeTag b) = b

-- | Erased function type as a kind (@KTy (Nat -> Nat)@).
idFunKind :: forall (f :: Nat -> Nat). Bool -> Bool
idFunKind b = b
