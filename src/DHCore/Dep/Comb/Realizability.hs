{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Realizability of Gödel's System T types over the combinator term model
("DHCore.Dep.Comb.Algebra").

See Note [Realizability over the combinator term model].
-}
module DHCore.Dep.Comb.Realizability (
    -- * Realizers of System T types
    numeralC (..),
    NatReal (..),
    Realizes,
    realizesConv,

    -- * System T structure on the term model
    IsSysTAlgebra (..),

    -- * The MicroHs instance
    recStepMhs (..),
    recMhs (..),
    recMhsStepsZ,
    recMhsStepsS,
    mhsSysT,

    -- * The pure {S, K} instance
    skSysT,
) where

import DHCore.Dep.Comb.Algebra (IsCombinatoryAlgebra, combTermIsCombinatoryAlgebra)
import DHCore.Dep.Comb.Confluence (
    CombConv,
    CombStep (..),
    CombStepsTo,
    combConvAppL,
    combConvPsubst,
    combConvTrans,
    combJoinToConv,
    combStarToConv,
 )
import DHCore.Dep.Comb.Elim (lowerToSKJoin)
import DHCore.Dep.Comb.Syntax (CombOp (..), CombTerm (..), lowerToSK (..), psubstComb (..))
import DHCore.Dep.Hilbert.BetaSyntax (TTy (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))

{- Note [Realizability over the combinator term model]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module interprets each System T type as a set of combinator terms
(its realizers). The arrow follows Miquel, "Implicative algebras: a new
foundation for realizability and forcing", MSCS 2020 (arXiv:1802.00528),
and its Lean form in paperlib,
@PaperLib/CategoryTheory/Logic/ImplicativeAlgebra.lean@,
@CategoryTheory.ImplicativeAlgebra.ofCombinatoryAlgebra@:

  @U => V = { r | for each a in U, r a is in V }@.

'Realizes' states this arrow for every 'CombTerm' argument, not only for
the images of System T terms.

The carrier is the concrete term model: 'CombTerm', application 'CApp', and
the equivalence 'CombConv'. The laws of a combinatory algebra hold only up
to 'CombConv' (see Note [Combinatory algebra up to an equivalence] in
"DHCore.Dep.Comb.Algebra"). Thus every set of realizers must be closed
under 'CombConv'. 'realizesConv' proves this closure by induction on the
retained type.

The numerals and the recursor are parameters. An instance gives five
realizers: @k@ and @s@ for 'TK' and 'TS', @z@ and @sc@ for 'TZ' and
'TSucc', and @r@ for 'TRec'. A term @c@ realizes 'TNat' when @c@ converts
to the numeral @sc (sc (... (sc z)))@ ('numeralC'). One fundamental
theorem then serves the full MicroHs basis and the pure @{S, K}@ basis.
The @{S, K}@ realizers come from the MicroHs realizers through
'lowerToSK'.

'RedSN' ("DHCore.Dep.Hilbert.SystemTCompileSN") is not an instance of this
model. 'RedSN' is a predicate on 'TTerm' under 'FullTStep', and it is not
closed under backward conversion. Let @omega@ be the untyped term
@S I I (S I I)@. Then @TK TZ omega@ steps to 'TZ', which is strongly
normalizing, but @TK TZ omega@ itself is not: its argument loops. The
link to 'RedSN' is that the translation of System T terms maps each
'FullTStep' to a 'CombConv'.

Signatures (planned for Slice 13c-2):

  * @numeralC :: CombTerm -> CombTerm -> Nat -> CombTerm@
  * @NatReal z sc c@: @c@ converts to @numeralC z sc n@ for some @n@.
  * @Realizes z sc ty c@: closed type family on 'TTy'.
  * @realizesConv :: foreach ty c -> CombConv c c' -> Realizes z sc ty c'
      -> Realizes z sc ty c@.
  * @IsSysTAlgebra k s z sc r@: 'IsCombinatoryAlgebra' at @k@ and @s@, and
    the two recursor laws up to 'CombConv'.
  * @tToComb :: CombTerm -> CombTerm -> CombTerm -> CombTerm -> CombTerm
      -> TTerm -> CombTerm@
  * @realizeSysT :: IsSysTAlgebra k s z sc r -> HasSysT t ty
      -> Realizes z sc ty (tToComb k s z sc r t)@
  * @mhsSysT@ (MicroHs basis, recursor @Y F@) and @skSysT@ (pure
    @{S, K}@, through 'lowerToSKJoin' and 'combConvPsubst').
  * @compiledRealizes :: CompiledSysT sig e ty -> CompiledRealizer sig e ty@
  * @tToCombFullStep :: IsSysTAlgebra k s z sc r -> FullTStep a b
      -> CombConv (tToComb k s z sc r a) (tToComb k s z sc r b)@
-}

-- | The numeral @sc (sc (... (sc z)))@ with @n@ applications of @sc@.
numeralC :: CombTerm -> CombTerm -> Nat -> CombTerm
numeralC z _ Zero = z
numeralC z sc (Succ n) = CApp sc (numeralC z sc n)

-- | @c@ realizes 'TNat': it converts to a numeral of the system @(z, sc)@.
type NatReal :: CombTerm -> CombTerm -> CombTerm -> Type
data NatReal z sc c where
    MkNatReal :: foreach (n :: Nat) -> CombConv c (numeralC z sc n) -> NatReal z sc c

{- | Realizers of a System T type over the numeral system @(z, sc)@.
See Note [Realizability over the combinator term model].
-}
type Realizes :: CombTerm -> CombTerm -> TTy -> CombTerm -> Type
type family Realizes z sc ty c where
    Realizes z sc TNat c = NatReal z sc c
    Realizes z sc (TArr a b) f =
        foreach (x :: CombTerm) -> Realizes z sc a x -> Realizes z sc b (CApp f x)

-- | Realizers are closed under backward conversion (saturation).
realizesConv ::
    forall (z :: CombTerm) (sc :: CombTerm) {c' :: CombTerm}.
    foreach (ty :: TTy) (c :: CombTerm) ->
    CombConv c c' ->
    Realizes z sc ty c' ->
    Realizes z sc ty c
realizesConv TNat _ conv (MkNatReal n conv') = MkNatReal n (combConvTrans conv conv')
realizesConv (TArr a b) c conv rf =
    \x rx -> realizesConv @z @sc b (CApp c x) (combConvAppL x conv) (rf x rx)

{- | System T structure on the term model over the realizers @k@, @s@
(combinators), @z@, @sc@ (numerals) and @r@ (recursor). The recursor laws
hold up to 'CombConv' for all arguments.
See Note [Realizability over the combinator term model].
-}
type IsSysTAlgebra :: CombTerm -> CombTerm -> CombTerm -> CombTerm -> CombTerm -> Type
data IsSysTAlgebra k s z sc r where
    MkIsSysTAlgebra ::
        { staComb :: IsCombinatoryAlgebra CombTerm CApp k s CombConv
        , staRecZ :: foreach (x :: CombTerm) (f :: CombTerm) -> CombConv (CApp (CApp (CApp r x) f) z) x
        , staRecS ::
            foreach (x :: CombTerm) (f :: CombTerm) (m :: CombTerm) ->
            CombConv (CApp (CApp (CApp r x) f) (CApp sc m)) (CApp (CApp f m) (CApp (CApp (CApp r x) f) m))
        } ->
        IsSysTAlgebra k s z sc r

{- Note [The MicroHs recursor]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The MicroHs instance uses Scott numerals: zero is @K@ and successor is
@J@ (@K z s -> z@ and @J m z s -> s m@). These are the combinators that
'compileOpt' gives for the Scott constructors of @Nat@.

The recursor is @Y F@. The step function @F@ satisfies
@F r x f n ->* n x (S f (r x f))@. Bracket abstraction by hand gives
@F = B (S' B P) (B (S S))@:

  * @[n] (n x (S f (r x f))) = P x (S f (r x f))@, because @P a b n -> n a b@.
  * @[f] (P x (S f (r x f))) = B (P x) (S S (r x))@.
  * @[x] (B (P x) (S S (r x))) = S' B P (B (S S) r)@.
  * @[r] (S' B P (B (S S) r)) = B (S' B P) (B (S S))@.

Then @Y F x f K ->* K x _ -> x@ (6 steps), and
@Y F x f (J m) ->* J m x (S f (Y F x f)) -> S f (Y F x f) m
-> f m (Y F x f m)@ (9 steps). Every step is a forward 'CombStep', so the
laws need no extensionality.
-}

-- | The step function @B (S' B P) (B (S S))@ of the MicroHs recursor. See Note [The MicroHs recursor].
recStepMhs :: CombTerm
recStepMhs =
    CApp
        (CApp (CComb CB) (CApp (CApp (CComb CS') (CComb CB)) (CComb CP)))
        (CApp (CComb CB) (CApp (CComb CS) (CComb CS)))

-- | The MicroHs recursor @Y F@. See Note [The MicroHs recursor].
recMhs :: CombTerm
recMhs = CApp (CComb CY) recStepMhs

-- | The zero law of the MicroHs recursor as a reduction (6 steps).
recMhsStepsZ :: forall x f. CombStepsTo (CApp (CApp (CApp recMhs x) f) (CComb CK)) x
recMhsStepsZ =
    StarStep
        (CAppL (CAppL (CAppL CStepY)))
        ( StarStep
            (CAppL (CAppL (CAppL CStepB)))
            ( StarStep
                (CAppL (CAppL CStepS'))
                (StarStep (CAppL CStepB) (StarStep CStepP (StarStep CStepK StarRefl)))
            )
        )

-- | The successor law of the MicroHs recursor as a reduction (9 steps).
recMhsStepsS ::
    forall x f m.
    CombStepsTo
        (CApp (CApp (CApp recMhs x) f) (CApp (CComb CJ) m))
        (CApp (CApp f m) (CApp (CApp (CApp recMhs x) f) m))
recMhsStepsS =
    StarStep
        (CAppL (CAppL (CAppL CStepY)))
        ( StarStep
            (CAppL (CAppL (CAppL CStepB)))
            ( StarStep
                (CAppL (CAppL CStepS'))
                ( StarStep
                    (CAppL CStepB)
                    ( StarStep
                        CStepP
                        ( StarStep
                            CStepJ
                            ( StarStep
                                (CAppL (CAppL CStepB))
                                (StarStep (CAppL CStepS) (StarStep CStepS StarRefl))
                            )
                        )
                    )
                )
            )
        )

-- | The MicroHs instance: @K@, @S@, Scott numerals @K@ and @J@, and the recursor @Y F@.
mhsSysT :: IsSysTAlgebra (CComb CK) (CComb CS) (CComb CK) (CComb CJ) recMhs
mhsSysT =
    MkIsSysTAlgebra
        { staComb = combTermIsCombinatoryAlgebra
        , staRecZ = \x f -> combStarToConv (CApp (CApp (CApp recMhs x) f) (CComb CK)) recMhsStepsZ
        , staRecS = \x f m -> combStarToConv (CApp (CApp (CApp recMhs x) f) (CApp (CComb CJ) m)) recMhsStepsS
        }

{- Note [Lowering the recursor laws to {S, K}]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The @{S, K}@ realizers are the MicroHs realizers after 'lowerToSK'. 'K'
and 'S' do not change. The successor is @lowerToSK J@ and the recursor is
@lowerToSK (Y F)@. The types write these as applications of 'lowerToSK'.
A nullary name for them does not unfold when the type checker compares it
with a constructor application, so a named constant would not work.

The recursor laws move to @{S, K}@ in three steps. First, state the
MicroHs law at the variables @CVar 0@, @CVar 1@ and @CVar 2@
('recMhsStepsZ', 'recMhsStepsS'). Second, 'lowerToSKJoin' turns the
reduction into a joinable pair in @{S, K}@, and 'combJoinToConv' turns it
into a conversion. 'lowerToSK' maps each 'CApp' to a 'CApp' and keeps each
'CVar', so the lowered law has the same shape. Third, 'combConvPsubst'
puts the real arguments in place of the variables. The realizers are
closed, so the substitution does not change them.

The arrow of 'Realizes' quantifies over every argument, so a realizer does
not stay a realizer when only the realizer is lowered. Thus the laws move,
and the fundamental theorem runs again on the lowered realizers.
-}

-- | The zero law of @lowerToSK recMhs@. See Note [Lowering the recursor laws to {S, K}].
skRecZ :: foreach (x :: CombTerm) (f :: CombTerm) -> CombConv (CApp (CApp (CApp (lowerToSK recMhs) x) f) (CComb CK)) x
skRecZ x f =
    combConvPsubst
        [x, f]
        ( combJoinToConv
            (lowerToSK (CApp (CApp (CApp recMhs (CVar Zero)) (CVar (Succ Zero))) (CComb CK)))
            (CVar Zero)
            (lowerToSKJoin (CApp (CApp (CApp recMhs (CVar Zero)) (CVar (Succ Zero))) (CComb CK)) recMhsStepsZ)
        )

-- | The successor law of @lowerToSK recMhs@. See Note [Lowering the recursor laws to {S, K}].
skRecS ::
    foreach (x :: CombTerm) (f :: CombTerm) (m :: CombTerm) ->
    CombConv
        (CApp (CApp (CApp (lowerToSK recMhs) x) f) (CApp (lowerToSK (CComb CJ)) m))
        (CApp (CApp f m) (CApp (CApp (CApp (lowerToSK recMhs) x) f) m))
skRecS x f m =
    combConvPsubst
        [x, f, m]
        ( combJoinToConv
            (lowerToSK (CApp (CApp (CApp recMhs (CVar Zero)) (CVar (Succ Zero))) (CApp (CComb CJ) (CVar (Succ (Succ Zero))))))
            ( lowerToSK
                ( CApp
                    (CApp (CVar (Succ Zero)) (CVar (Succ (Succ Zero))))
                    (CApp (CApp (CApp recMhs (CVar Zero)) (CVar (Succ Zero))) (CVar (Succ (Succ Zero))))
                )
            )
            ( lowerToSKJoin
                (CApp (CApp (CApp recMhs (CVar Zero)) (CVar (Succ Zero))) (CApp (CComb CJ) (CVar (Succ (Succ Zero)))))
                recMhsStepsS
            )
        )

-- | The pure @{S, K}@ instance: the MicroHs realizers after 'lowerToSK'.
skSysT :: IsSysTAlgebra (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs)
skSysT =
    MkIsSysTAlgebra
        { staComb = combTermIsCombinatoryAlgebra
        , staRecZ = skRecZ
        , staRecS = skRecS
        }
