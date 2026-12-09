{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Laws of a category stated with the bare family @MorEq@ of dependent-math
('BareCatLaws'), the triangle law for a composite proved from them
('bareTriComp'), and the link between 'NatTri' and @MorEq@ at 'NatLECat'.

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [Laws with the bare MorEq family].
-}
module Data.Category.Slice.Rel.Bare.Dependent (
    BareCatLaws (..),
    bareTriComp,
    natBareTriComp,
    natTriMorEq,
    morEqNatTri,
) where

import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Dependent (CompMor, IdMor, MorEq, ThinEq (..))
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatTri (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))

{- Note [Laws with the bare MorEq family]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The family @MorEq@ of dependent-math is open. At a generic @hom@, where
the family does not reduce, a constructor field that mentions it makes
its datatype non-positive, so a generic datatype cannot hold a law with
@MorEq@ (see Note [Slices by relations] in
"Data.Category.Slice.Rel.Dependent"). At 'NatLECat', @MorEq@ reduces to
@ThinEq@, and a field with it is positive. A class method and a function
type can mention @MorEq@ at a generic @hom@, and the functions stay
total. Thus:

  * 'BareCatLaws' states the laws of a category with the bare families
    @MorEq@, @IdMor@ and @CompMor@: symmetry, transitivity, the
    congruence of composition in each argument, the identity laws and
    associativity. It has no superclass, so its dictionary has no method
    of @GenCat@.
  * 'bareTriComp' proves the triangle law for a composite from these
    laws: if @q . m1 = p@ and @r . m2 = q@, then @r . (m2 . m1) = p@.
  * At 'NatLECat', 'natTriMorEq' and 'morEqNatTri' convert between the
    relation 'NatTri' and @MorEq@ by 'MkThinEq' and 'MkNatTri'. No datatype
    and no @MkEqMor@ is necessary.

The identity laws and associativity take their arrows as retained
arguments, as @idLeft@, @idRight@ and @compAssoc@ of dependent-math do.
The other laws take erased arguments.
-}

{- | Laws of a category with the bare family @MorEq@.
See Note [Laws with the bare MorEq family].
-}
class BareCatLaws (hom :: obj -> obj -> Type) where
    -- | Symmetry.
    bareSym ::
        forall (a :: obj) (b :: obj) (f :: hom a b) (g :: hom a b).
        MorEq hom a b f g ->
        MorEq hom a b g f

    -- | Transitivity.
    bareTrans ::
        forall (a :: obj) (b :: obj) (f :: hom a b) (g :: hom a b) (h :: hom a b).
        MorEq hom a b f g ->
        MorEq hom a b g h ->
        MorEq hom a b f h

    -- | Congruence of composition in its left argument.
    bareCongL ::
        forall (a :: obj) (b :: obj) (c :: obj) (g1 :: hom b c) (g2 :: hom b c) (f :: hom a b).
        MorEq hom b c g1 g2 ->
        MorEq hom a c (CompMor hom a b c g1 f) (CompMor hom a b c g2 f)

    -- | Congruence of composition in its right argument.
    bareCongR ::
        forall (a :: obj) (b :: obj) (c :: obj) (g :: hom b c) (f1 :: hom a b) (f2 :: hom a b).
        MorEq hom a b f1 f2 ->
        MorEq hom a c (CompMor hom a b c g f1) (CompMor hom a b c g f2)

    -- | Left identity.
    bareIdL ::
        forall {a :: obj} {b :: obj}.
        foreach (f :: hom a b) ->
        MorEq hom a b (CompMor hom a b b (IdMor hom b) f) f

    -- | Right identity.
    bareIdR ::
        forall {a :: obj} {b :: obj}.
        foreach (f :: hom a b) ->
        MorEq hom a b (CompMor hom a a b f (IdMor hom a)) f

    -- | Associativity.
    bareAssoc ::
        forall {a :: obj} {b :: obj} {c :: obj} {d :: obj}.
        foreach (h :: hom c d) ->
        foreach (g :: hom b c) ->
        foreach (f :: hom a b) ->
        MorEq hom a d (CompMor hom a b d (CompMor hom b c d h g) f) (CompMor hom a c d h (CompMor hom a b c g f))

{- | The triangle law for a composite: if @q . m1 = p@ and @r . m2 = q@,
then @r . (m2 . m1) = p@.
See Note [Laws with the bare MorEq family].
-}
bareTriComp ::
    forall {obj :: Type} (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) (c :: obj) (x :: obj) (p :: hom a x) (q :: hom b x).
    (BareCatLaws hom) =>
    foreach (r :: hom c x) ->
    foreach (m2 :: hom b c) ->
    foreach (m1 :: hom a b) ->
    MorEq hom a x (CompMor hom a b x q m1) p ->
    MorEq hom b x (CompMor hom b c x r m2) q ->
    MorEq hom a x (CompMor hom a c x r (CompMor hom a b c m2 m1)) p
bareTriComp r m2 m1 e1 e2 =
    bareTrans
        @_
        @hom
        @a
        @x
        @(CompMor hom a c x r (CompMor hom a b c m2 m1))
        @(CompMor hom a b x (CompMor hom b c x r m2) m1)
        @p
        ( bareSym
            @_
            @hom
            @a
            @x
            @(CompMor hom a b x (CompMor hom b c x r m2) m1)
            @(CompMor hom a c x r (CompMor hom a b c m2 m1))
            (bareAssoc r m2 m1)
        )
        ( bareTrans
            @_
            @hom
            @a
            @x
            @(CompMor hom a b x (CompMor hom b c x r m2) m1)
            @(CompMor hom a b x q m1)
            @p
            (bareCongL @_ @hom @a @b @x @(CompMor hom b c x r m2) @q @m1 e2)
            e1
        )

-- | 'NatLECat' is thin, so each law holds by 'MkThinEq'.
instance BareCatLaws NatLECat where
    bareSym _ = MkThinEq
    bareTrans _ _ = MkThinEq
    bareCongL _ = MkThinEq
    bareCongR _ = MkThinEq
    bareIdL _ = MkThinEq
    bareIdR _ = MkThinEq
    bareAssoc _ _ _ = MkThinEq

-- | 'bareTriComp' at 'NatLECat'.
natBareTriComp ::
    forall (a :: Nat) (b :: Nat) (c :: Nat) (x :: Nat) (p :: NatLECat a x) (q :: NatLECat b x).
    foreach (r :: NatLECat c x) ->
    foreach (m2 :: NatLECat b c) ->
    foreach (m1 :: NatLECat a b) ->
    MorEq NatLECat a x (CompMor NatLECat a b x q m1) p ->
    MorEq NatLECat b x (CompMor NatLECat b c x r m2) q ->
    MorEq NatLECat a x (CompMor NatLECat a c x r (CompMor NatLECat a b c m2 m1)) p
natBareTriComp = bareTriComp @NatLECat @a @b @c @x @p @q

-- | A triangle of 'NatTri' as a law with @MorEq@. See Note [Laws with the bare MorEq family].
natTriMorEq ::
    forall {x :: Nat} {a :: Nat} {b :: Nat} {p :: NatLECat a x} {q :: NatLECat b x} {m :: NatLECat a b}.
    NatTri x p q m ->
    MorEq NatLECat a x (CompMor NatLECat a b x q m) p
natTriMorEq _ = MkThinEq

-- | A law with @MorEq@ as a triangle of 'NatTri'. See Note [Laws with the bare MorEq family].
morEqNatTri ::
    forall (x :: Nat) (a :: Nat) (b :: Nat) (p :: NatLECat a x) (q :: NatLECat b x) (m :: NatLECat a b).
    MorEq NatLECat a x (CompMor NatLECat a b x q m) p ->
    NatTri x p q m
morEqNatTri _ = MkNatTri
