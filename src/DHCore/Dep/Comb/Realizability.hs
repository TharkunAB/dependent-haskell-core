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

    -- * The fundamental theorem
    tToComb (..),
    realizeK,
    realizeS,
    realizeSucc,
    realizeRecAt,
    realizeRec,
    realizeSysT,

    -- * Compiled System T programs in {S, K}
    tToSKBasis,
    CompiledRealizer (..),
    compiledRealizes,

    -- * Link to full System T reduction
    tToCombFullStep,
    tToCombFullSteps,
    realizedNumeral,

    -- * The compiled lambda program
    compiledK,
    compiledS,
    compiledZ,
    compiledSucc,
    compiledRec,
    compiledLamSysT,
    skibcyToSKJoin,
    skibcyToSKConv,
    improveTSoundSK,
    tToCombImage,
    compiledBridge,
    compiledBridgeProbe,
    compiledLamRealizes,

    -- * Realizers of closed logical derivations
    logicalRealizes,
) where

import DHCore.Dep.Comb.Algebra (IsCombinatoryAlgebra (..), combTermIsCombinatoryAlgebra)
import DHCore.Dep.Comb.Bracket (improveTSound)
import DHCore.Dep.Comb.Confluence (
    CombConv (..),
    CombJoin,
    CombStep (..),
    CombStepsTo,
    combConvAppL,
    combConvPsubst,
    combConvSym,
    combConvTrans,
    combJoinToConv,
    combStarToConv,
 )
import DHCore.Dep.Comb.Elim (
    BasisSK,
    InBasis (..),
    MemOp (..),
    elimOpForward,
    elimOpForwardStar,
    elimOpStarJoin,
    lowerToSKBasis,
    lowerToSKJoin,
    specB,
    specC,
    specI,
    specY,
 )
import DHCore.Dep.Comb.Lambda (LTerm (..))
import DHCore.Dep.Comb.Syntax (
    CombOp (..),
    CombTerm (..),
    compileOpen (..),
    compileOpt (..),
    defOf (..),
    elimOp (..),
    improveT (..),
    lowerToSK (..),
    lowerToSKIBCY (..),
    psubstComb (..),
 )
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Hilbert.BetaSyntax (TTerm (..), TTy (..), eraseTTermToLam (..), natToScottBoolLam (..))
import DHCore.Dep.Hilbert.SystemT (HasSysT (..), IsNumeral (..))
import DHCore.Dep.Hilbert.SystemTCompile (CompiledSysT (..), SystemTFragment, compileSystemT)
import DHCore.Dep.Hilbert.SystemTCompileCore (RAdeq)
import DHCore.Dep.Hilbert.SystemTCompileSN (FullTStep (..), FullTSteps, fullStepTarget, whnfStepsToFullSteps)
import DHCore.Dep.Hilbert.SystemTCompileSyntax (SysTTyDesc, descToSkel (..), descToTTy (..))
import DHCore.Dep.Logical.Skeleton (skel0 (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType)
import DHCore.Dep.Sig (RoleTable, Sig)
import DHCore.Dep.Syntax (Expr, Ty)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))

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
"Data.Algebra.Combinatory.Dependent"). Thus every set of realizers must be closed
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

Signatures (this module):

  * @numeralC :: CombTerm -> CombTerm -> Nat -> CombTerm@
  * @NatReal z sc c@: @c@ converts to @numeralC z sc n@ for some @n@.
  * @Realizes z sc ty c@: closed type family on 'TTy'.
  * @realizesConv :: foreach ty c -> CombConv c c' -> Realizes z sc ty c'
      -> Realizes z sc ty c@.
  * @IsSysTAlgebra k s z sc r@: 'IsCombinatoryAlgebra' at @k@ and @s@, and
    the two recursor laws up to 'CombConv'.
  * @tToComb :: CombTerm -> CombTerm -> CombTerm -> CombTerm -> CombTerm
      -> TTerm -> CombTerm@
  * @realizeSysT :: foreach k s z sc r -> IsSysTAlgebra k s z sc r
      -> foreach t ty -> HasSysT t ty
      -> Realizes z sc ty (tToComb k s z sc r t)@
  * @mhsSysT@ (MicroHs basis, recursor @Y F@) and @skSysT@ (pure
    @{S, K}@, through 'lowerToSKJoin' and 'combConvPsubst').
  * @tToSKBasis :: foreach t -> InBasis BasisSK (image of t)@: the
    @{S, K}@ image contains only @S@ and @K@.
  * @compiledRealizes :: CompiledSysT sig e ty -> CompiledRealizer sig e ty@.
    A 'CompiledRealizer' keeps the System T program @tt@ of the compiled
    Core term @e@, the role table and the skeleton equation that tie the
    System T type to the Core type, the typing of @tt@, the adequacy
    relation 'RAdeq' to the erased @e@, the basis proof, the proof that the
    @{S, K}@ image of @tt@ realizes its type, and the proof that the
    compiled lambda program of @tt@ realizes its type. See Note [Lowering the recursor laws to {S, K}] for
    the form of the image.
  * @tToCombFullStep :: foreach k s z sc r -> IsSysTAlgebra k s z sc r
      -> foreach a -> FullTStep a b
      -> CombConv (tToComb k s z sc r a) (tToComb k s z sc r b)@, and
    'tToCombFullSteps' for 'FullTSteps'.
  * @realizedNumeral :: foreach k s z sc r -> IsSysTAlgebra k s z sc r
      -> foreach t -> IsNumeral t n
      -> CombConv (tToComb k s z sc r t) (numeralC z sc n)@: the numeral
    that a realizer of 'TNat' gives is the value of the System T term.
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
On the current compiler, a nullary name for @lowerToSK recMhs@ did not
unfold in the type of 'skRecZ' when the type checker compared it with the
lowered law. The types also write the @{S, K}@ image of a System T term @t@
as the full application
@tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) t@.
A wrapper function for it mentions the constant 'recMhs', and such a
wrapper does not reduce under the given equality of a @foreach@ match, in
its own module or in a module that imports it (see
@repros/ConstantInWrapperUnderMatch@).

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

-- | Translate a System T term into combinators over the realizers @k@, @s@, @z@, @sc@ and @r@.
tToComb :: CombTerm -> CombTerm -> CombTerm -> CombTerm -> CombTerm -> TTerm -> CombTerm
tToComb _ s _ _ _ TS = s
tToComb k _ _ _ _ TK = k
tToComb _ _ z _ _ TZ = z
tToComb _ _ _ sc _ TSucc = sc
tToComb _ _ _ _ r TRec = r
tToComb k s z sc r (TApp f a) = CApp (tToComb k s z sc r f) (tToComb k s z sc r a)

-- | @k@ realizes @a -> b -> a@.
realizeK ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    foreach (a :: TTy) (b :: TTy) ->
    Realizes z sc (TArr a (TArr b a)) k
realizeK k _ z sc _ alg a _ =
    \x rx y _ -> realizesConv @z @sc a (CApp (CApp k x) y) (caK (staComb alg) @y x) rx

-- | @s@ realizes @(a -> b -> c) -> (a -> b) -> a -> c@.
realizeS ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    foreach (a :: TTy) (b :: TTy) (c :: TTy) ->
    Realizes z sc (TArr (TArr a (TArr b c)) (TArr (TArr a b) (TArr a c))) s
realizeS _ s z sc _ alg _ _ c =
    \x rx y ry w rw ->
        realizesConv @z @sc c (CApp (CApp (CApp s x) y) w) (caS (staComb alg) x y w) (rx w rw (CApp y w) (ry w rw))

-- | @sc@ realizes @Nat -> Nat@.
realizeSucc ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    Realizes z sc (TArr TNat TNat) sc
realizeSucc _ _ _ sc _ alg = \_ (MkNatReal n conv) -> MkNatReal (Succ n) (caAppR (staComb alg) sc conv)

-- | The recursor at a numeral, by induction on the numeral.
realizeRecAt ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    foreach (a :: TTy) (x :: CombTerm) ->
    Realizes z sc a x ->
    foreach (f :: CombTerm) ->
    Realizes z sc (TArr TNat (TArr a a)) f ->
    foreach (n :: Nat) ->
    Realizes z sc a (CApp (CApp (CApp r x) f) (numeralC z sc n))
realizeRecAt _ _ z sc r alg a x rx f _ Zero =
    realizesConv @z @sc a (CApp (CApp (CApp r x) f) z) (staRecZ alg x f) rx
realizeRecAt k s z sc r alg a x rx f rf (Succ n) =
    realizesConv
        @z
        @sc
        a
        (CApp (CApp (CApp r x) f) (CApp sc (numeralC z sc n)))
        (staRecS alg x f (numeralC z sc n))
        ( rf
            (numeralC z sc n)
            (MkNatReal n CCRefl)
            (CApp (CApp (CApp r x) f) (numeralC z sc n))
            (realizeRecAt k s z sc r alg a x rx f rf n)
        )

-- | @r@ realizes @a -> (Nat -> a -> a) -> Nat -> a@.
realizeRec ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    foreach (a :: TTy) ->
    Realizes z sc (TArr a (TArr (TArr TNat (TArr a a)) (TArr TNat a))) r
realizeRec k s z sc r alg a =
    \x rx f rf n (MkNatReal m conv) ->
        realizesConv
            @z
            @sc
            a
            (CApp (CApp (CApp r x) f) n)
            (caAppR (staComb alg) (CApp (CApp r x) f) conv)
            (realizeRecAt k s z sc r alg a x rx f rf m)

{- | Fundamental theorem: the translation of a well-typed System T term
realizes its type. See Note [Realizability over the combinator term model].
-}
realizeSysT ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    foreach (t :: TTerm) (ty :: TTy) ->
    HasSysT t ty ->
    Realizes z sc ty (tToComb k s z sc r t)
realizeSysT k s z sc r alg TS _ (HTS (Is a) (Is b) (Is c)) = realizeS k s z sc r alg a b c
realizeSysT k s z sc r alg TK _ (HTK (Is a) (Is b)) = realizeK k s z sc r alg a b
realizeSysT _ _ _ _ _ _ TZ _ HTZ = MkNatReal Zero CCRefl
realizeSysT k s z sc r alg TSucc _ HTSucc = realizeSucc k s z sc r alg
realizeSysT k s z sc r alg TRec _ (HTRec (Is a)) = realizeRec k s z sc r alg a
realizeSysT k s z sc r alg (TApp f e) b (HTApp (Is a) hf he) =
    realizeSysT k s z sc r alg f (TArr a b) hf (tToComb k s z sc r e) (realizeSysT k s z sc r alg e a he)

{- | The pure @{S, K}@ image of a System T term (the translation over the
realizers of 'skSysT') contains only @S@ and @K@.
-}
tToSKBasis ::
    foreach (t :: TTerm) ->
    InBasis BasisSK (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) t)
tToSKBasis TS = IBComb MemHere
tToSKBasis TK = IBComb (MemThere MemHere)
tToSKBasis TZ = IBComb (MemThere MemHere)
tToSKBasis TSucc = lowerToSKBasis (CComb CJ)
tToSKBasis TRec = lowerToSKBasis recMhs
tToSKBasis (TApp f a) = IBApp (tToSKBasis f) (tToSKBasis a)

{- | A compiled System T program, with two @{S, K}@ realizers of its System T
type: the image 'tToComb' over 'skSysT', and the literal compiled lambda
program. The skeleton equation ties the System T type to @ty@. See
Note [The compiled lambda constants and the bridge].
-}
type CompiledRealizer :: Sig -> Expr -> Ty -> Type
data CompiledRealizer sig e ty where
    MkCompiledRealizer ::
        foreach (rt :: RoleTable) (desc :: SysTTyDesc) (tt :: TTerm) ->
        descToSkel desc :~: skel0 sig rt ty ->
        HasSysT tt (descToTTy desc) ->
        RAdeq desc tt (eraseTerm e) ->
        InBasis BasisSK (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) tt) ->
        Realizes
            (CComb CK)
            (lowerToSK (CComb CJ))
            (descToTTy desc)
            (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) tt) ->
        Realizes (CComb CK) (lowerToSK (CComb CJ)) (descToTTy desc) (lowerToSK (compileOpt (eraseTTermToLam tt))) ->
        CompiledRealizer sig e ty

-- | The @{S, K}@ image and the compiled lambda program of every compiled System T program realize its type.
compiledRealizes :: CompiledSysT sig e ty -> CompiledRealizer sig e ty
compiledRealizes (MkCompiledSysT rt desc tt skel hSys ad) =
    MkCompiledRealizer
        rt
        desc
        tt
        skel
        hSys
        ad
        (tToSKBasis tt)
        ( realizeSysT
            (CComb CK)
            (CComb CS)
            (CComb CK)
            (lowerToSK (CComb CJ))
            (lowerToSK recMhs)
            skSysT
            tt
            (descToTTy desc)
            hSys
        )
        (compiledLamRealizes tt (descToTTy desc) hSys)

{- | Each full System T step maps to a conversion of the translations. See
Note [Realizability over the combinator term model].
-}
tToCombFullStep ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    foreach (a :: TTerm) ->
    FullTStep a b ->
    CombConv (tToComb k s z sc r a) (tToComb k s z sc r b)
tToCombFullStep k s z sc r alg (TApp (TApp (TApp TS x) y) w) FTStepS =
    caS (staComb alg) (tToComb k s z sc r x) (tToComb k s z sc r y) (tToComb k s z sc r w)
tToCombFullStep k s z sc r alg (TApp (TApp TK x) y) FTStepK =
    caK (staComb alg) @(tToComb k s z sc r y) (tToComb k s z sc r x)
tToCombFullStep k s z sc r alg (TApp (TApp (TApp TRec x) f) TZ) FTStepRecZ =
    staRecZ alg (tToComb k s z sc r x) (tToComb k s z sc r f)
tToCombFullStep k s z sc r alg (TApp (TApp (TApp TRec x) f) (TApp TSucc m)) FTStepRecS =
    staRecS alg (tToComb k s z sc r x) (tToComb k s z sc r f) (tToComb k s z sc r m)
tToCombFullStep k s z sc r alg (TApp f a) (FTStepAppL st) =
    caAppL (staComb alg) (tToComb k s z sc r a) (tToCombFullStep k s z sc r alg f st)
tToCombFullStep k s z sc r alg (TApp f a) (FTStepAppR st) =
    caAppR (staComb alg) (tToComb k s z sc r f) (tToCombFullStep k s z sc r alg a st)

-- | Each full System T reduction maps to a conversion of the translations.
tToCombFullSteps ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    foreach (a :: TTerm) ->
    FullTSteps a b ->
    CombConv (tToComb k s z sc r a) (tToComb k s z sc r b)
tToCombFullSteps _ _ _ _ _ _ _ StarRefl = CCRefl
tToCombFullSteps k s z sc r alg a (StarStep st rest) = case fullStepTarget a st of
    Reveal a' Refl -> combConvTrans (tToCombFullStep k s z sc r alg a st) (tToCombFullSteps k s z sc r alg a' rest)

-- | Recover the retained right endpoint of a full System T reduction.
fullStepsTarget :: forall {b :: TTerm}. foreach (a :: TTerm) -> FullTSteps a b -> Inspect b
fullStepsTarget a StarRefl = Reveal a Refl
fullStepsTarget a (StarStep st rest) = case fullStepTarget a st of
    Reveal a' Refl -> fullStepsTarget a' rest

{- | The translation of a System T term that evaluates to the numeral @n@
converts to the numeral @n@ of the algebra. Thus the numeral that
'realizeSysT' gives at 'TNat' is the value of the term.
-}
realizedNumeral ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    foreach (t :: TTerm) ->
    IsNumeral t n ->
    CombConv (tToComb k s z sc r t) (numeralC z sc n)
realizedNumeral k s z sc r alg t (NumZero st) = tToCombFullSteps k s z sc r alg t (whnfStepsToFullSteps st)
realizedNumeral k s z sc r alg t (NumSucc st rest) = case fullStepsTarget t (whnfStepsToFullSteps st) of
    Reveal y Refl -> case y of
        TApp _ m ->
            combConvTrans
                (tToCombFullSteps k s z sc r alg t (whnfStepsToFullSteps st))
                (caAppR (staComb alg) sc (realizedNumeral k s z sc r alg m rest))

{- Note [The compiled lambda constants and the bridge]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The compiler translates a System T term @t@ to the lambda term
@eraseTTermToLam t@ (Scott numerals), and then to the @{S, K}@ program
@lowerToSK (compileOpt (eraseTTermToLam t))@. 'compileSystemTToSK' emits
@lowerToSK (compileOpt (natToScottBoolLam t))@, at 'TNat' only. The lambda
term 'natToScottBoolLam' applies @eraseTTermToLam t@ to two arguments,
@\a b. a@ and @\m a b. b@. The bridge connects the program to the image
of 'realizeSysT':

  @CombConv (lowerToSK (compileOpt (eraseTTermToLam t))) (IMG t)@, with
  @IMG t = tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) t@.

The bridge holds for every System T term, at every type. There is no
restriction to 'TNat' or to the probe.

1. The compiled constants. 'compileOpt' maps the lambda form of each
   constant to a realizer of 'mhsSysT': 'TK' and 'TZ' to @K@, 'TS' to @S@,
   'TSucc' to @J@, and 'TRec' to 'recMhs' (@Y F@ with
   @F = B (S' B P) (B (S S))@). These are syntactic equalities, not only
   conversions. The type checker proves them by 'Refl' ('compiledK' to
   'compiledRec'). For 'TRec', it also proves that @lowerToSK@ of the
   'compileOpen' form is @lowerToSK recMhs@ (the 'TRec' case of
   'tToCombImage'). Thus the instance with the
   compiled lambda constants is 'skSysT'. Without 'improveT', 'compileOpen' gives
   @B K (C I)@ for 'TSucc', and 'improveT' rewrites it to @J@ (@B K@ to
   @Z@, @C I@ to @U@, @Z U@ to @J@). After 'lowerToSK', the five
   'compileOpen' forms are equal to the five constants of 'skSysT'. For
   'TSucc' this is so because the passes replace @J@ by @Z U@, @Z@ by
   @B K@ and @U@ by @C I@.

2. 'compileOpt' and application. 'compileOpen' maps @LApp a b@ to the
   'CApp' of the two parts. Each pass of 'lowerToSK' maps 'CApp' to 'CApp'.
   'improveT' is not a homomorphism: 'improveTApp' rewrites an application
   with an atomic head (for example @K (K x)@ to @K2 x@, and @Y (K x)@ to
   @x@). These lemmas give soundness after lowering:

     a. 'improveTSound' ("DHCore.Dep.Comb.Bracket"):
        @CombConv (lowerToSKIBCY (improveT t)) (lowerToSKIBCY t)@.
     b. By definition, @lowerToSK t@ is
        @elimI (elimY (elimB (elimC (lowerToSKIBCY t))))@. The pass lemmas
        'elimOpForwardStar' (@C@), 'elimOpForward' (@B@, @I@) and
        'elimOpStarJoin' (@Y@) map each step to a joinable pair. Thus the
        four passes keep 'CombConv' ('lowerToSKJoin' without its first
        pass).
     c. From a and b: @CombConv (lowerToSK (improveT t)) (lowerToSK t)@ for
        every combinator term @t@.

   Then @lowerToSK (compileOpt (LApp a b))@ converts to
   @lowerToSK (compileOpen (LApp a b))@ (c). By definition, this is
   @CApp (lowerToSK (compileOpen a)) (lowerToSK (compileOpen b))@. It
   converts to @CApp (lowerToSK (compileOpt a)) (lowerToSK (compileOpt b))@
   (c on each part, and 'combConvApp'). This holds for every lambda term,
   closed or open.

   The bridge does not use this form at each node. By induction on @t@,
   @lowerToSK (compileOpen (eraseTTermToLam t))@ is equal to @IMG t@: point
   1 gives the leaves, and the homomorphisms give 'TApp'. One use of c at
   the root then gives the bridge. For 'natToScottBoolLam', the same root
   step gives a conversion to @IMG t@ applied to the lowered 'compileOpen'
   forms of the two arguments.

3. No reduction under a binder. Combinator terms have no binders. The
   recursor laws are head reductions at variable arguments ('recMhsStepsZ',
   6 steps; 'recMhsStepsS', 9 steps), moved to @{S, K}@ as in
   Note [Lowering the recursor laws to {S, K}]. The successor law ends in
   @f m (r x f m)@: the step @Y F -> F (Y F)@ keeps @Y F@ as the argument
   @r@, and the compiled continuation @S f (r x f)@ (the compiled form of
   @\m. s m (r z s m)@) reduces at the head by the @S@ rule. In general,
   'abstract0App' gives the beta law of a compiled abstraction as a
   conversion for each argument. Thus an inner abstraction reduces when it
   is applied. The xi rule is necessary only to compare two abstractions
   that are not applied. The laws and the bridge do not do that.

Signatures (this module), with @IMG@ as above:

  * 'compiledK', 'compiledS', 'compiledZ', 'compiledSucc', 'compiledRec':
    @compileOpt (eraseTTermToLam c)@ is equal to the MicroHs realizer.
  * 'compiledLamSysT': 'IsSysTAlgebra' at the five constants
    @lowerToSK (compileOpt (eraseTTermToLam c))@. It is 'skSysT'.
  * 'skibcyToSKConv' (point 2b, from 'skibcyToSKJoin'):
    @foreach (a :: CombTerm) -> CombConv a b
      -> CombConv (elimI (elimY (elimB (elimC a)))) (elimI (elimY (elimB (elimC b))))@
  * @improveTSoundSK :: foreach (t :: CombTerm)
      -> CombConv (lowerToSK (improveT t)) (lowerToSK t)@
  * @tToCombImage :: foreach (t :: TTerm)
      -> lowerToSK (compileOpen (eraseTTermToLam t)) :~: IMG t@
  * @compiledBridge :: foreach (t :: TTerm)
      -> CombConv (lowerToSK (compileOpt (eraseTTermToLam t))) (IMG t)@, and
    'compiledBridgeProbe' for @natToScottBoolLam t@.
  * @compiledLamRealizes :: foreach (t :: TTerm) (ty :: TTy) -> HasSysT t ty
      -> Realizes (CComb CK) (lowerToSK (CComb CJ)) ty
           (lowerToSK (compileOpt (eraseTTermToLam t)))@, from 'realizeSysT',
    'compiledBridge' and 'realizesConv'.
  * @logicalRealizes :: foreach sig e ty -> LogicalHasType sig [] L0 e ty
      -> SystemTFragment sig [] e ty -> CompiledRealizer sig e ty@: each
    closed Layer-1 derivation that 'compileSystemT' accepts has the two
    realizers of 'CompiledRealizer'. It is 'compiledRealizes' after
    'compileSystemT', and 'RAdeq' ties the realizers to @e@.
-}

-- | The lambda form of 'TK' compiles to @K@. See Note [The compiled lambda constants and the bridge].
compiledK :: compileOpt (eraseTTermToLam TK) :~: CComb CK
compiledK = Refl

-- | The lambda form of 'TS' compiles to @S@.
compiledS :: compileOpt (eraseTTermToLam TS) :~: CComb CS
compiledS = Refl

-- | The lambda form of 'TZ' compiles to @K@.
compiledZ :: compileOpt (eraseTTermToLam TZ) :~: CComb CK
compiledZ = Refl

-- | The lambda form of 'TSucc' compiles to @J@.
compiledSucc :: compileOpt (eraseTTermToLam TSucc) :~: CComb CJ
compiledSucc = Refl

-- | The lambda form of 'TRec' compiles to 'recMhs', written out.
compiledRec ::
    compileOpt (eraseTTermToLam TRec)
        :~: CApp
                (CComb CY)
                ( CApp
                    (CApp (CComb CB) (CApp (CApp (CComb CS') (CComb CB)) (CComb CP)))
                    (CApp (CComb CB) (CApp (CComb CS) (CComb CS)))
                )
compiledRec = Refl

-- | The System T algebra of the compiled lambda constants. It is 'skSysT'.
compiledLamSysT ::
    IsSysTAlgebra
        (lowerToSK (compileOpt (eraseTTermToLam TK)))
        (lowerToSK (compileOpt (eraseTTermToLam TS)))
        (lowerToSK (compileOpt (eraseTTermToLam TZ)))
        (lowerToSK (compileOpt (eraseTTermToLam TSucc)))
        (lowerToSK (compileOpt (eraseTTermToLam TRec)))
compiledLamSysT = skSysT

{- | The last four passes of 'lowerToSK' (@C@, @B@, @Y@, @I@) map a
reduction to a joinable pair. This is 'lowerToSKJoin' without its first
pass.
-}
skibcyToSKJoin ::
    foreach (a :: CombTerm) ->
    CombStepsTo a b ->
    CombJoin
        (elimOp CI (defOf CI) (elimOp CY (defOf CY) (elimOp CB (defOf CB) (elimOp CC (defOf CC) a))))
        (elimOp CI (defOf CI) (elimOp CY (defOf CY) (elimOp CB (defOf CB) (elimOp CC (defOf CC) b))))
skibcyToSKJoin a st =
    case elimOpStarJoin
        CY
        (defOf CY)
        specY
        (elimOp CB (defOf CB) (elimOp CC (defOf CC) a))
        (elimOpForward CB (defOf CB) specB (elimOpForwardStar CC (defOf CC) specC st)) of
        MkJoin fw bw -> MkJoin (elimOpForward CI (defOf CI) specI fw) (elimOpForward CI (defOf CI) specI bw)

-- | The last four passes of 'lowerToSK' keep 'CombConv'.
skibcyToSKConv ::
    foreach (a :: CombTerm) ->
    CombConv a b ->
    CombConv
        (elimOp CI (defOf CI) (elimOp CY (defOf CY) (elimOp CB (defOf CB) (elimOp CC (defOf CC) a))))
        (elimOp CI (defOf CI) (elimOp CY (defOf CY) (elimOp CB (defOf CB) (elimOp CC (defOf CC) b))))
skibcyToSKConv _ CCRefl = CCRefl
skibcyToSKConv a (CCFwd y st rest) =
    combConvTrans
        ( combJoinToConv
            (elimOp CI (defOf CI) (elimOp CY (defOf CY) (elimOp CB (defOf CB) (elimOp CC (defOf CC) a))))
            (elimOp CI (defOf CI) (elimOp CY (defOf CY) (elimOp CB (defOf CB) (elimOp CC (defOf CC) y))))
            (skibcyToSKJoin a (StarStep st StarRefl))
        )
        (skibcyToSKConv y rest)
skibcyToSKConv a (CCBwd y st rest) =
    combConvTrans
        ( combConvSym
            (elimOp CI (defOf CI) (elimOp CY (defOf CY) (elimOp CB (defOf CB) (elimOp CC (defOf CC) y))))
            ( combJoinToConv
                (elimOp CI (defOf CI) (elimOp CY (defOf CY) (elimOp CB (defOf CB) (elimOp CC (defOf CC) y))))
                (elimOp CI (defOf CI) (elimOp CY (defOf CY) (elimOp CB (defOf CB) (elimOp CC (defOf CC) a))))
                (skibcyToSKJoin y (StarStep st StarRefl))
            )
        )
        (skibcyToSKConv y rest)

-- | 'improveT' is sound after the full lowering to @{S, K}@ ('improveTSound' and 'skibcyToSKConv').
improveTSoundSK :: foreach (t :: CombTerm) -> CombConv (lowerToSK (improveT t)) (lowerToSK t)
improveTSoundSK t = skibcyToSKConv (lowerToSKIBCY (improveT t)) (improveTSound t)

-- | Without 'improveT', the lowered compiled lambda program is the @{S, K}@ image of the term.
tToCombImage ::
    foreach (t :: TTerm) ->
    lowerToSK (compileOpen (eraseTTermToLam t))
        :~: tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) t
tToCombImage TS = Refl
tToCombImage TK = Refl
tToCombImage TZ = Refl
tToCombImage TSucc = Refl
tToCombImage TRec = Refl
tToCombImage (TApp f a) = case tToCombImage f of
    Refl -> case tToCombImage a of
        Refl -> Refl

-- | The compiled lambda program converts to the @{S, K}@ image of the term.
compiledBridge ::
    foreach (t :: TTerm) ->
    CombConv
        (lowerToSK (compileOpt (eraseTTermToLam t)))
        (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) t)
compiledBridge t = case tToCombImage t of
    Refl -> improveTSoundSK (compileOpen (eraseTTermToLam t))

-- | The program of 'compileSystemTToSK' converts to the @{S, K}@ image applied to the two lowered arguments.
compiledBridgeProbe ::
    foreach (t :: TTerm) ->
    CombConv
        (lowerToSK (compileOpt (natToScottBoolLam t)))
        ( CApp
            ( CApp
                (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) t)
                (lowerToSK (compileOpen (LLam (LLam (LVar (Succ Zero))))))
            )
            (lowerToSK (compileOpen (LLam (LLam (LLam (LVar Zero))))))
        )
compiledBridgeProbe t = case tToCombImage t of
    Refl -> improveTSoundSK (compileOpen (natToScottBoolLam t))

-- | The compiled lambda program of a well-typed System T term realizes its type.
compiledLamRealizes ::
    foreach (t :: TTerm) (ty :: TTy) ->
    HasSysT t ty ->
    Realizes (CComb CK) (lowerToSK (CComb CJ)) ty (lowerToSK (compileOpt (eraseTTermToLam t)))
compiledLamRealizes t ty ht =
    realizesConv
        @(CComb CK)
        @(lowerToSK (CComb CJ))
        ty
        (lowerToSK (compileOpt (eraseTTermToLam t)))
        (compiledBridge t)
        (realizeSysT (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) skSysT t ty ht)

{- | Each closed Layer-1 derivation that 'compileSystemT' accepts has the
realizers of 'CompiledRealizer'. See
Note [The compiled lambda constants and the bridge].
-}
logicalRealizes ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalHasType sig [] L0 e ty ->
    SystemTFragment sig [] e ty ->
    CompiledRealizer sig e ty
logicalRealizes sig e ty dl frag = compiledRealizes (compileSystemT sig e ty dl frag)
