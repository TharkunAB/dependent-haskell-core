{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The identity and associativity laws of the slice category, stated on
the arrows with the bare family @MorEq@.

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [Laws of the slice category].
-}
module Data.Category.Slice.Rel.Laws.Dependent (
    sliceIdLeftArrow,
    sliceIdRightArrow,
    sliceAssocArrow,
) where

import Data.Category.Dependent (CompMor, IdMor, MorEq)
import Data.Category.Slice.Rel.Bare.Dependent (BareCatLaws (..))
import Data.Kind (Type)

{- Note [Laws of the slice category]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Two slice morphisms are equal when their arrows are equal by @MorEq@. The
triangle proofs do not count, because a triangle is a proposition about
the arrows. @sliceCompArrow@ returns, for the arrows @m2@ and @m1@ of its
arguments, the composite @h@ with a proof of @cr m2 m1 h@, and
@sliceComp@ packs this @h@ as the arrow of its result. @sliceIdArrow@
returns the identity @i@ with a proof of @ir i@, and @sliceId@ packs this
@i@. So the laws of the slice category for @sliceComp@ and @sliceId@ are
laws of the relations @cr@ and @ir@, and they apply to the proofs that
@sliceCompArrow@ and @sliceIdArrow@ return:

  * left identity ('sliceIdLeftArrow'): if @ir i@ and @cr i m h@, then
    @h = m@;
  * right identity ('sliceIdRightArrow'): if @ir i@ and @cr m i h@, then
    @h = m@;
  * associativity ('sliceAssocArrow'): if @cr m2 m1 h12@, @cr m3 h12 h@,
    @cr m3 m2 h23@ and @cr h23 m1 h'@, then @h = h'@.

We cannot state these laws on 'SHom' values. The arrow of a slice
morphism is an existential, and a datatype that holds @MorEq@ at a
generic @hom@ is not positive (Note [Laws with the bare MorEq family] in
"Data.Category.Slice.Rel.Bare.Dependent"). A function type can hold
@MorEq@, so each law is a function.

The proofs use the laws of the base category ('BareCatLaws') and the
soundness of the relations, as function arguments: @cr g f h@ gives
@h = CompMor g f@, and @ir i@ gives @i = IdMor a@.

Follow-up: no law here says that the composite respects @MorEq@ (if
@m1 = m1'@ and @m2 = m2'@, @cr m2 m1 h@ and @cr m2' m1' h'@, then
@h = h'@). It follows from the soundness of @cr@ and the congruence laws
'bareCongL' and 'bareCongR', but we do not state it yet.
-}

{- | Left identity of the slice category, on the arrows.
See Note [Laws of the slice category].
-}
sliceIdLeftArrow ::
    forall
        {obj :: Type}
        (hom :: obj -> obj -> Type)
        (cr :: forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type)
        (ir :: forall (a :: obj). hom a a -> Type)
        (a :: obj)
        (b :: obj)
        (i :: hom b b)
        (h :: hom a b).
    (BareCatLaws hom) =>
    ( forall {a1 :: obj} {b1 :: obj} {c1 :: obj} {g1 :: hom b1 c1} {f1 :: hom a1 b1} {h1 :: hom a1 c1}.
      cr g1 f1 h1 ->
      MorEq hom a1 c1 h1 (CompMor hom a1 b1 c1 g1 f1)
    ) ->
    (forall {a1 :: obj} {i1 :: hom a1 a1}. ir i1 -> MorEq hom a1 a1 i1 (IdMor hom a1)) ->
    foreach (m :: hom a b) ->
    ir i ->
    cr i m h ->
    MorEq hom a b h m
sliceIdLeftArrow compSound idSound m ii ch =
    bareTrans
        @_
        @hom
        @a
        @b
        @h
        @(CompMor hom a b b i m)
        @m
        (compSound ch)
        ( bareTrans
            @_
            @hom
            @a
            @b
            @(CompMor hom a b b i m)
            @(CompMor hom a b b (IdMor hom b) m)
            @m
            (bareCongL @_ @hom @a @b @b @i @(IdMor hom b) @m (idSound ii))
            (bareIdL m)
        )

{- | Right identity of the slice category, on the arrows.
See Note [Laws of the slice category].
-}
sliceIdRightArrow ::
    forall
        {obj :: Type}
        (hom :: obj -> obj -> Type)
        (cr :: forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type)
        (ir :: forall (a :: obj). hom a a -> Type)
        (a :: obj)
        (b :: obj)
        (i :: hom a a)
        (h :: hom a b).
    (BareCatLaws hom) =>
    ( forall {a1 :: obj} {b1 :: obj} {c1 :: obj} {g1 :: hom b1 c1} {f1 :: hom a1 b1} {h1 :: hom a1 c1}.
      cr g1 f1 h1 ->
      MorEq hom a1 c1 h1 (CompMor hom a1 b1 c1 g1 f1)
    ) ->
    (forall {a1 :: obj} {i1 :: hom a1 a1}. ir i1 -> MorEq hom a1 a1 i1 (IdMor hom a1)) ->
    foreach (m :: hom a b) ->
    ir i ->
    cr m i h ->
    MorEq hom a b h m
sliceIdRightArrow compSound idSound m ii ch =
    bareTrans
        @_
        @hom
        @a
        @b
        @h
        @(CompMor hom a a b m i)
        @m
        (compSound ch)
        ( bareTrans
            @_
            @hom
            @a
            @b
            @(CompMor hom a a b m i)
            @(CompMor hom a a b m (IdMor hom a))
            @m
            (bareCongR @_ @hom @a @a @b @m @i @(IdMor hom a) (idSound ii))
            (bareIdR m)
        )

{- | Associativity of the slice category, on the arrows.
See Note [Laws of the slice category].
-}
sliceAssocArrow ::
    forall
        {obj :: Type}
        (hom :: obj -> obj -> Type)
        (cr :: forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type)
        (a :: obj)
        (b :: obj)
        (c :: obj)
        (d :: obj)
        (h12 :: hom a c)
        (h :: hom a d)
        (h23 :: hom b d)
        (h' :: hom a d).
    (BareCatLaws hom) =>
    ( forall {a1 :: obj} {b1 :: obj} {c1 :: obj} {g1 :: hom b1 c1} {f1 :: hom a1 b1} {h1 :: hom a1 c1}.
      cr g1 f1 h1 ->
      MorEq hom a1 c1 h1 (CompMor hom a1 b1 c1 g1 f1)
    ) ->
    foreach (m3 :: hom c d) ->
    foreach (m2 :: hom b c) ->
    foreach (m1 :: hom a b) ->
    cr m2 m1 h12 ->
    cr m3 h12 h ->
    cr m3 m2 h23 ->
    cr h23 m1 h' ->
    MorEq hom a d h h'
sliceAssocArrow compSound m3 m2 m1 c12 c1 c23 c2 =
    bareTrans
        @_
        @hom
        @a
        @d
        @h
        @(CompMor hom a c d m3 h12)
        @h'
        (compSound c1)
        ( bareTrans
            @_
            @hom
            @a
            @d
            @(CompMor hom a c d m3 h12)
            @(CompMor hom a c d m3 (CompMor hom a b c m2 m1))
            @h'
            (bareCongR @_ @hom @a @c @d @m3 @h12 @(CompMor hom a b c m2 m1) (compSound c12))
            ( bareTrans
                @_
                @hom
                @a
                @d
                @(CompMor hom a c d m3 (CompMor hom a b c m2 m1))
                @(CompMor hom a b d (CompMor hom b c d m3 m2) m1)
                @h'
                ( bareSym
                    @_
                    @hom
                    @a
                    @d
                    @(CompMor hom a b d (CompMor hom b c d m3 m2) m1)
                    @(CompMor hom a c d m3 (CompMor hom a b c m2 m1))
                    (bareAssoc m3 m2 m1)
                )
                ( bareTrans
                    @_
                    @hom
                    @a
                    @d
                    @(CompMor hom a b d (CompMor hom b c d m3 m2) m1)
                    @(CompMor hom a b d h23 m1)
                    @h'
                    ( bareCongL
                        @_
                        @hom
                        @a
                        @b
                        @d
                        @(CompMor hom b c d m3 m2)
                        @h23
                        @m1
                        (bareSym @_ @hom @b @d @h23 @(CompMor hom b c d m3 m2) (compSound c23))
                    )
                    (bareSym @_ @hom @a @d @h' @(CompMor hom a b d h23 m1) (compSound c2))
                )
            )
        )
