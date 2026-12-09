{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Chosen pullbacks in the thin category 'NatLECat' of dependent-math (the
naturals ordered by @<=@), as specifications: the pullback of @y -> x@
and @b -> x@ is @'minNat' y b@. Also the specifications of the identity
and of the composition of 'NatLECat'.

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [Pullbacks of naturals by specifications].
-}
module Data.Category.Slice.Rel.Nat.Pullback.Dependent (
    LeReflTy,
    LeMinGlb,
    NatLEProof,
    NatCompTy,
    minNatSpec,
    leReflTySpec,
    minLeftSpec,
    minRightSpec,
    leMinGlbSpec,
    natLEProofSpec,
    natPbFstSpec,
    natPbSndSpec,
    natPbPairSpec,
    natIdSpec,
    natCompSpec,
    leTransSpec,
) where

import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Dependent (PreorderMor (..))
import Data.Category.Limits.Dependent (MinLeftLE, MinRightLE)
import Data.Nat.Dependent (LE (..), Nat (..), minNat (..))
import Data.Nat.Dependent.Properties (leTrans (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

{- Note [Pullbacks of naturals by specifications]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'NatLECat' is thin. The pullback of @y -> x@ and @b -> x@ is
@'minNat' y b@. The projections are the proofs 'MinLeftLE' and
'MinRightLE' of "Data.Category.Limits.Dependent", which also uses them
for the product @natMeetProduct@. The pairing of @a -> y@ and @a -> b@
is the greatest-lower-bound proof 'LeMinGlb'.

Each proof at the type level is a closed type family, and each
specification mirrors its family by recursion. This is the pattern of
@PlusLE@ and @plusLESpec@ in dependent-math. A specification returns
'Inspect' of the type-level value, so a caller gets a retained value
with a known type-level identity.

The specifications 'natIdSpec' and 'natCompSpec' give the identity and
the composite of 'NatLECat' in the same way. For the composite, see
Note [NatCompTy stands in for compNatLE].
-}

{- Note [NatCompTy stands in for compNatLE]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The composite of 'NatLECat' in dependent-math is @compNatLE@. The
compiler gives @compNatLE@ no checked equations: its two arguments have
types that share an index (@NatLECat n p@ and @NatLECat m n@), and it
matches both. The repro is @repros/RetainedIndexCtorNoTable.hs@. Thus
@compNatLE g f@ does not reduce at the type level (GHC-05617), and it is
not a retained index (GHC-83605).

The closed family 'NatCompTy' stands in for @compNatLE@ until the
compiler has a fix. It mirrors @compNatLE@ and @compPreorder@ by cases,
and 'natCompSpec' mirrors 'NatCompTy'. 'leTrans' of dependent-base
reduces at the type level, and 'leTransSpec' gives its value.

When the fix lands:

  * Replace 'NatCompTy' by @compNatLE@ in the result type of
    'natCompSpec', and in 'NatComp' and 'SigmaRel' of
    "Data.Category.Slice.Rel.Nat.Graph.Dependent".
  * Delete 'NatCompTy'. If @Reveal (compNatLE g f) Refl@ is then a
    retained index, the callers of 'natCompSpec' can use it, and
    'natCompSpec' can go too.
  * Check that @repros/RetainedIndexCtorNoTable.hs@ compiles.
-}

-- | Type-level reflexivity of @<=@.
type LeReflTy :: forall (n :: Nat) -> LE n n
type family LeReflTy n where
    LeReflTy Zero = LEZero
    LeReflTy (Succ n) = LESucc (LeReflTy n)

-- | Type-level proof that a lower bound of two naturals is at most their minimum.
type LeMinGlb :: forall {x :: Nat} {m :: Nat} {n :: Nat}. LE x m -> LE x n -> LE x (minNat m n)
type family LeMinGlb xm xn where
    LeMinGlb LEZero _ = LEZero
    LeMinGlb (LESucc xm) (LESucc xn) = LESucc (LeMinGlb xm xn)

-- | Type-level @<=@ proof of a morphism of 'NatLECat'.
type NatLEProof :: forall {m :: Nat} {n :: Nat}. NatLECat m n -> LE m n
type family NatLEProof p where
    NatLEProof (MkNatLECat m _ PreId) = LeReflTy m
    NatLEProof (MkNatLECat _ _ (PreStep mn)) = mn

{- | The type-level composite of 'NatLECat'. It stands in for @compNatLE@
of dependent-math. See Note [NatCompTy stands in for compNatLE].
-}
type NatCompTy :: forall {a :: Nat} {b :: Nat} {c :: Nat}. NatLECat b c -> NatLECat a b -> NatLECat a c
type family NatCompTy g f where
    NatCompTy (MkNatLECat c c PreId) (MkNatLECat a c f) = MkNatLECat a c f
    NatCompTy (MkNatLECat b c (PreStep bc)) (MkNatLECat b b PreId) = MkNatLECat b c (PreStep bc)
    NatCompTy (MkNatLECat b c (PreStep bc)) (MkNatLECat a b (PreStep ab)) = MkNatLECat a c (PreStep (leTrans ab bc))

-- | The value of @'minNat' m n@.
minNatSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (minNat m n)
minNatSpec Zero _ = Reveal Zero Refl
minNatSpec (Succ m) n = minNatSuccSpec m n

-- | The value of @'minNat' (Succ m) n@.
minNatSuccSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (minNat (Succ m) n)
minNatSuccSpec _ Zero = Reveal Zero Refl
minNatSuccSpec m (Succ n) = case minNatSpec m n of
    Reveal k Refl -> Reveal (Succ k) Refl

-- | The value of 'LeReflTy'.
leReflTySpec :: foreach (n :: Nat) -> Inspect (LeReflTy n)
leReflTySpec Zero = Reveal LEZero Refl
leReflTySpec (Succ n) = case leReflTySpec n of
    Reveal r Refl -> Reveal (LESucc r) Refl

-- | The value of 'MinLeftLE'.
minLeftSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MinLeftLE m n)
minLeftSpec Zero _ = Reveal LEZero Refl
minLeftSpec (Succ m) n = minLeftSuccSpec m n

-- | The value of @'MinLeftLE' (Succ m) n@.
minLeftSuccSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MinLeftLE (Succ m) n)
minLeftSuccSpec _ Zero = Reveal LEZero Refl
minLeftSuccSpec m (Succ n) = case minLeftSpec m n of
    Reveal r Refl -> Reveal (LESucc r) Refl

-- | The value of 'MinRightLE'.
minRightSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MinRightLE m n)
minRightSpec Zero _ = Reveal LEZero Refl
minRightSpec (Succ m) n = minRightSuccSpec m n

-- | The value of @'MinRightLE' (Succ m) n@.
minRightSuccSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MinRightLE (Succ m) n)
minRightSuccSpec _ Zero = Reveal LEZero Refl
minRightSuccSpec m (Succ n) = case minRightSpec m n of
    Reveal r Refl -> Reveal (LESucc r) Refl

-- | The value of 'LeMinGlb'.
leMinGlbSpec ::
    forall {x :: Nat} {m :: Nat} {n :: Nat}.
    foreach (xm :: LE x m) ->
    foreach (xn :: LE x n) ->
    Inspect (LeMinGlb xm xn)
leMinGlbSpec LEZero _ = Reveal LEZero Refl
leMinGlbSpec (LESucc xm) (LESucc xn) = case leMinGlbSpec xm xn of
    Reveal r Refl -> Reveal (LESucc r) Refl

-- | The value of 'NatLEProof'.
natLEProofSpec :: forall {m :: Nat} {n :: Nat}. foreach (p :: NatLECat m n) -> Inspect (NatLEProof p)
natLEProofSpec (MkNatLECat m _ PreId) = leReflTySpec m
natLEProofSpec (MkNatLECat _ _ (PreStep mn)) = Reveal mn Refl

-- | The first projection of the chosen pullback.
natPbFstSpec ::
    forall {y :: Nat} {x :: Nat} {b :: Nat}.
    foreach (f :: NatLECat y x) ->
    foreach (q :: NatLECat b x) ->
    Inspect (MkNatLECat (minNat y b) y (PreStep (MinLeftLE y b)))
natPbFstSpec (MkNatLECat y _ _) (MkNatLECat b _ _) = case minNatSpec y b of
    Reveal yb Refl -> case minLeftSpec y b of
        Reveal r Refl -> Reveal (MkNatLECat yb y (PreStep r)) Refl

-- | The second projection of the chosen pullback.
natPbSndSpec ::
    forall {y :: Nat} {x :: Nat} {b :: Nat}.
    foreach (f :: NatLECat y x) ->
    foreach (q :: NatLECat b x) ->
    Inspect (MkNatLECat (minNat y b) b (PreStep (MinRightLE y b)))
natPbSndSpec (MkNatLECat y _ _) (MkNatLECat b _ _) = case minNatSpec y b of
    Reveal yb Refl -> case minRightSpec y b of
        Reveal r Refl -> Reveal (MkNatLECat yb b (PreStep r)) Refl

-- | The pairing into the chosen pullback.
natPbPairSpec ::
    forall {y :: Nat} {x :: Nat} {b :: Nat} {a :: Nat}.
    foreach (f :: NatLECat y x) ->
    foreach (q :: NatLECat b x) ->
    foreach (h1 :: NatLECat a y) ->
    foreach (h2 :: NatLECat a b) ->
    Inspect (MkNatLECat a (minNat y b) (PreStep (LeMinGlb (NatLEProof h1) (NatLEProof h2))))
natPbPairSpec (MkNatLECat y _ _) (MkNatLECat b _ _) h1 h2 = case h1 of
    MkNatLECat a _ _ -> case minNatSpec y b of
        Reveal yb Refl -> case natLEProofSpec h1 of
            Reveal p1 Refl -> case natLEProofSpec h2 of
                Reveal p2 Refl -> case leMinGlbSpec p1 p2 of
                    Reveal g Refl -> Reveal (MkNatLECat a yb (PreStep g)) Refl

-- | The value of the identity of 'NatLECat' at @n@.
natIdSpec :: foreach (n :: Nat) -> Inspect (MkNatLECat n n PreId)
natIdSpec n = Reveal (MkNatLECat n n PreId) Refl

{- | The value of the composite @'NatCompTy' g f@.
See Note [Pullbacks of naturals by specifications].
-}
natCompSpec ::
    forall {a :: Nat} {b :: Nat} {c :: Nat}.
    foreach (g :: NatLECat b c) ->
    foreach (f :: NatLECat a b) ->
    Inspect (NatCompTy g f)
natCompSpec (MkNatLECat _ c PreId) (MkNatLECat a _ f) = Reveal (MkNatLECat a c f) Refl
natCompSpec (MkNatLECat _ c (PreStep bc)) (MkNatLECat a _ PreId) = Reveal (MkNatLECat a c (PreStep bc)) Refl
natCompSpec (MkNatLECat _ c (PreStep bc)) (MkNatLECat a _ (PreStep ab)) = case leTransSpec ab bc of
    Reveal ac Refl -> Reveal (MkNatLECat a c (PreStep ac)) Refl

-- | The value of @'leTrans' mn np@.
leTransSpec ::
    forall {m :: Nat} {n :: Nat} {p :: Nat}.
    foreach (mn :: LE m n) ->
    foreach (np :: LE n p) ->
    Inspect (leTrans mn np)
leTransSpec LEZero _ = Reveal LEZero Refl
leTransSpec (LESucc mn) (LESucc np) = case leTransSpec mn np of
    Reveal r Refl -> Reveal (LESucc r) Refl
