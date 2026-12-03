{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}

{- | Expressions ('TTm') in constructor fields, GADT constructor equations,
existential slot kinds, newtype representations, and mutually recursive
bindings in real GHC Core (slice 8c).
-}
module DepSlotTm where

import Data.Coerce (coerce)
import Data.Type.Equality ((:~:) (Refl))

data Nat = Z | S Nat

plus :: Nat -> Nat -> Nat
plus Z b = b
plus (S a) b = S (plus a b)

plusZero :: foreach (n :: Nat) -> plus n Z :~: n
plusZero Z = Refl
plusZero (S m) = case plusZero m of
    Refl -> Refl

data Cell (n :: Nat) = Cell

-- | GADT constructor equation containing a term expression (@plus a b@).
data Two (n :: Nat) where
    Pair :: Cell a -> Cell b -> Two (plus a b)

pair :: Cell a -> Cell b -> Two (plus a b)
pair = Pair

keep :: Two n -> Two n
keep x = x

unpackTwo :: Two n -> Bool
unpackTwo (Pair Cell Cell) = True

data Tag (n :: Nat) = MkTag Bool

-- | Constructor field type containing a term expression (@plus n Z@).
data TmBox (n :: Nat) = MkTmBox (Tag (plus n Z))

mkTmBox :: forall (n :: Nat). Tag (plus n Z) -> TmBox n
mkTmBox = MkTmBox

useTmBox :: forall (n :: Nat). TmBox n -> Bool
useTmBox (MkTmBox (MkTag b)) = b

castTmBox :: foreach (n :: Nat) -> TmBox (plus n Z) -> TmBox n
castTmBox n box = case plusZero n of
    Refl -> box

-- | Newtype representation containing a term expression (@plus n Z@).
newtype TmWrap (n :: Nat) = MkTmWrap (Tag (plus n Z))

unwrapTmWrap :: forall (n :: Nat). TmWrap n -> Tag (plus n Z)
unwrapTmWrap = coerce

-- | Existential slot kind containing a term expression (@Tag (plus n Z)@).
data TmEx (n :: Nat) where
    MkTmEx :: forall (n :: Nat) (t :: Tag (plus n Z)). Bool -> TmEx n

useTmEx :: forall (n :: Nat). TmEx n -> Bool
useTmEx (MkTmEx b) = b

-- | Mutually recursive functions whose types contain term expressions.
evenTag :: foreach (n :: Nat) -> Tag (plus n Z)
evenTag Z = MkTag True
evenTag (S m) = case oddTag m of
    MkTag b -> MkTag b

oddTag :: foreach (n :: Nat) -> Tag (plus n Z)
oddTag Z = MkTag False
oddTag (S m) = case evenTag m of
    MkTag b -> MkTag b

-- | Closed evaluation tests.
evalPair :: Bool
evalPair = unpackTwo (pair (Cell @(S Z)) (Cell @Z))

evalCastTmBox :: Bool
evalCastTmBox = useTmBox (castTmBox (S Z) (mkTmBox (MkTag True)))

evalTmWrap :: Bool
evalTmWrap = case unwrapTmWrap (MkTmWrap @(S Z) (MkTag True)) of
    MkTag b -> b

evalTmEx :: Bool
evalTmEx = useTmEx (MkTmEx @(S Z) @(MkTag True) True)

evalEvenTag :: Bool
evalEvenTag = case evenTag (S (S Z)) of
    MkTag b -> b
