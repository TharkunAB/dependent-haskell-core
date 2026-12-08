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
) where

import DHCore.Dep.Comb.Confluence (CombConv, combConvAppL, combConvTrans)
import DHCore.Dep.Comb.Syntax (CombTerm (..))
import DHCore.Dep.Hilbert.BetaSyntax (TTy (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))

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
