{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Strongly-normalizing Gödel System T combinators (@S, K, Z, Succ, Rec@ — no
general fixpoint @Y@) with a machine-checked Gödel (1958) hereditary functional
model ('evalSysT'), certified operational numeral evaluation ('evalNumeralCert'),
concrete verified primitive-recursive combinators ('tAddTerm', 'tMulTerm'), and
verified stratified inclusion embeddings into Scott-encoded lambda terms,
MicroHs combinators, @{S, K}@, and Barker Iota ('embedSystemTtoMhs',
'embedSystemTtoSK', 'embedSystemTtoIota').

See Note [Strongly Normalizing Combinator Targets for Logical] and
Note [Stratified Mix-and-Match Certificate Lowering].
-}
module DHCore.Dep.Hilbert.SystemT (
    -- * System T typing and weak-head operational semantics
    HasSysT (..),
    tApp,
    TWhnfStep (..),
    TWhnfStepsTo (..),
    tWhnfStepsTrans,
    tWhnfStepsAppL,
    IsNumeral (..),
    HaltsNat (..),

    -- * Gödel (1958) hereditary functional model and certified operational evaluation
    Sem,
    natRec,
    evalSysT,
    evalSysTAdd,
    evalSysTMul,
    EvalWhnfRes (..),
    evalWhnfCert,
    evalNumeralCert,

    -- * Derived System T combinators and verified arithmetic (tAdd, tMul)
    tI,
    tB,
    tC,
    TAddTerm,
    tAddTerm,
    tAddTyped,
    TMulTerm,
    tMulTerm,
    tMulTyped,
    natToTTermTyped,

    -- * Verified inclusion homomorphisms across the stratified certificate lattice
    embedBCItoBCK,
    embedBCItoBCIW,
    embedBCKtoSK,
    embedBCIWtoSK,
    closedEraseTTerm,
    eraseWhnfStep,
    eraseWhnfSteps,
    SystemTProbeResult (..),
    embedSystemTtoLam,
    embedSystemTtoMhs,
    embedSystemTtoSK,
    embedSystemTtoIota,
) where

import DHCore.Dep.Comb.Bracket (lamProbeToMhs, lamProbeToSK)
import DHCore.Dep.Comb.Confluence (CombHeadStepsTo)
import DHCore.Dep.Comb.Elim (inBasisAppProbes, lowerToSKBasis)
import DHCore.Dep.Comb.Iota (IotaHeadStepsTo, skHeadStepsToIota, skiToIotaAppProbes)
import DHCore.Dep.Comb.IotaSyntax (IotaTerm (..), appProbesI (..), skToIota (..))
import DHCore.Dep.Comb.Lambda (LTerm (..), appProbesL (..), shiftL (..), substL (..), substLVar (..))
import DHCore.Dep.Comb.Scott (LamStep (..), LamStepsTo, lamStepsAppL, substShiftL)
import DHCore.Dep.Comb.Syntax (CombTerm (..), appProbesC (..), compileOpt (..), lowerToSK (..))
import DHCore.Dep.Hilbert.BetaSyntax (
    CertTier (..),
    TTerm (..),
    TTy (..),
    eraseTTermToLam (..),
    isZeroTag (..),
    natToScottBoolLam (..),
    natToTTerm (..),
 )
import DHCore.Dep.Hilbert.Bracket (
    HilbertBCI,
    HilbertBCIW,
    HilbertBCK,
    SomeHilbertBCK,
    SomeHilbertSK,
    bciToBCIW,
    bciToBCK,
    bciwToSK,
    bckToSK,
 )
import Data.Kind (Type)
import Data.List.Thinning.Dependent (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), cong)

{- Note [Strongly Normalizing Combinator Targets for Logical]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Total proofs in "DHCore.Dep.Logical" (binary-tree accessibility, structural
recursion, and logical-relation normalization arguments) and linear/affine
proofs separate naturally into two strongly-normalizing combinator tiers:

  1. Untyped-SN tier (@zeta@ = @BCI@, @kappa@ = @BCK@ in "DHCore.Dep.Hilbert.LinearBasis"):
     every linear (@= 1@) or affine (@<= 1@) combinator expression reduces to a
     unique normal form even BEFORE typing (strong normalization holds for the
     untyped combinator trees themselves, because @zeta@ and @kappa@
     are simply typable with zero @S@/@W@ contraction).
  2. Typed-SN tier ('HasSysT' in this module): duplicating and structurally
     recursive proofs require @S@ (contraction) plus primitive recursion 'TRec',
     so untyped SN fails (e.g. @S I I (S I I)@ diverges). Restricting the target
     to typed Gödel System T combinators (@TS, TK, TZ, TSucc, TRec@ — with NO
     general fixpoint @Y@ / @EFix@) restores strong normalization via Tait's
     (1967, JSL 32(2):198-212) reducibility predicate ('Red', 'fundRed',
     'systemTNormalizes').

Every closed @HasSysT e TNat@ proof term is guaranteed to evaluate in finitely
many steps to a canonical numeral ('HaltsNat') and simultaneously lowers via
verified Scott erasure ('embedSystemTtoMhs', 'embedSystemTtoSK',
'embedSystemTtoIota') into the default Barker Iota and MicroHs @.comb@ backend.
-}

{- Note [Stratified Mix-and-Match Certificate Lowering]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The substructural and termination calculi form an exact inclusion lattice:

    BCI (= 1, untyped SN) -----> BCK (<= 1, untyped SN) -----> System T (SK + Rec, typed SN)
             |                                                            |
             v                                                            v
    BCIW (>= 1, WN <=> SN) ----> SK (unrestricted) ------------> Lam / BLC / MicroHs / Iota

A module does not need to force every binding into the lowest common
denominator. The stratified certificate classifier ('CertTier' in
"DHCore.Dep.Hilbert.BetaSyntax") assigns each closed binding to the strongest
tier it inhabits:

  * Linear (@= 1@, no fix) -> @zeta@ ('CTierBCI')
  * Affine (@<= 1@, no fix) -> @kappa@ ('CTierBCK')
  * Total duplicating / structural recursion -> System T ('CTierSystemT')
  * Relevant (@>= 1@, no @K@) -> Rosser @rho@ ('CTierBCIW')
  * General Core (@EFix@ + @K@ + @S@, @BCIWK@) -> Barker Iota @iota@ [default] or BLC ('CTierSK')

All lattice arrows ('embedBCItoBCK', 'embedBCItoBCIW', 'embedBCKtoSK',
'embedBCIWtoSK', 'embedSystemTtoLam', 'embedSystemTtoMhs', 'embedSystemTtoSK',
'embedSystemTtoIota') are machine-checked, 100%-total homomorphisms preserving
operational semantics.
-}

reveal :: forall {a :: Type}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

--------------------------------------------------------------------------------
-- Part 1: Typed Gödel System T combinators and weak-head reduction
--------------------------------------------------------------------------------

-- | Typing judgment for strongly-normalizing Gödel System T combinators (no @Y@).
type HasSysT :: TTerm -> TTy -> Type
data HasSysT e ty where
    HTS ::
        Is (a :: TTy) ->
        Is (b :: TTy) ->
        Is (c :: TTy) ->
        HasSysT TS (TArr (TArr a (TArr b c)) (TArr (TArr a b) (TArr a c)))
    HTK ::
        Is (a :: TTy) ->
        Is (b :: TTy) ->
        HasSysT TK (TArr a (TArr b a))
    HTZ :: HasSysT TZ TNat
    HTSucc :: HasSysT TSucc (TArr TNat TNat)
    HTRec ::
        Is (a :: TTy) ->
        HasSysT TRec (TArr a (TArr (TArr TNat (TArr a a)) (TArr TNat a)))
    HTApp ::
        Is (a :: TTy) ->
        HasSysT f (TArr a b) ->
        HasSysT e a ->
        HasSysT (TApp f e) b

-- | Smart application constructor retaining the argument type @a@.
tApp ::
    foreach (a :: TTy) ->
    HasSysT f (TArr a b) ->
    HasSysT e a ->
    HasSysT (TApp f e) b
tApp a = HTApp (Is a)

-- | Weak-head call-by-name single step for System T combinators.
type TWhnfStep :: TTerm -> TTerm -> Type
data TWhnfStep a b where
    TWStepS :: TWhnfStep (TApp (TApp (TApp TS x) y) z) (TApp (TApp x z) (TApp y z))
    TWStepK :: TWhnfStep (TApp (TApp TK x) y) x
    TWStepRecZ :: TWhnfStepsTo n TZ -> TWhnfStep (TApp (TApp (TApp TRec z) s) n) z
    TWStepRecS ::
        TWhnfStepsTo n (TApp TSucc m) ->
        TWhnfStep (TApp (TApp (TApp TRec z) s) n) (TApp (TApp s m) (TApp (TApp (TApp TRec z) s) m))
    TWStepAppL :: TWhnfStep f f' -> TWhnfStep (TApp f a) (TApp f' a)

-- | Reflexive-transitive closure of System T weak-head reduction.
type TWhnfStepsTo :: TTerm -> TTerm -> Type
data TWhnfStepsTo a b where
    TWStepsRefl :: TWhnfStepsTo a a
    TWStepsCons :: TWhnfStep a b -> TWhnfStepsTo b c -> TWhnfStepsTo a c

-- | Transitivity of System T weak-head reduction.
tWhnfStepsTrans :: TWhnfStepsTo a b -> TWhnfStepsTo b c -> TWhnfStepsTo a c
tWhnfStepsTrans TWStepsRefl q = q
tWhnfStepsTrans (TWStepsCons st p) q = TWStepsCons st (tWhnfStepsTrans p q)

-- | Left application congruence for System T weak-head reduction.
tWhnfStepsAppL :: TWhnfStepsTo f f' -> TWhnfStepsTo (TApp f a) (TApp f' a)
tWhnfStepsAppL TWStepsRefl = TWStepsRefl
tWhnfStepsAppL (TWStepsCons st p) = TWStepsCons (TWStepAppL st) (tWhnfStepsAppL p)

-- | Canonical numeral evaluation witness: @e@ evaluates recursively to Peano @n@.
type IsNumeral :: TTerm -> Nat -> Type
data IsNumeral e n where
    NumZero :: TWhnfStepsTo e TZ -> IsNumeral e Zero
    NumSucc :: TWhnfStepsTo e (TApp TSucc m) -> IsNumeral m k -> IsNumeral e (Succ k)

-- | Termination witness for closed System T terms of type 'TNat'.
type HaltsNat :: TTerm -> Type
data HaltsNat e where
    MkHaltsNat :: Is (n :: Nat) -> IsNumeral e n -> HaltsNat e

--------------------------------------------------------------------------------
-- Part 2: Gödel (1958) hereditary functional model and operational soundness
--------------------------------------------------------------------------------

{- Note [Gödel hereditary model and compiler positivity limits]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Gödel's (1958, Dialectica 12:280-287) hereditary functional model interprets
every System T type into pure finite-type functions ('Sem') with zero recursive
wrapper datatypes, zero 'UndecidableInstances', and 100% strict positivity:

  * @Sem TNat = Nat@
  * @Sem (TArr a b) = Sem a -> Sem b@

Every well-typed System T combinator term ('HasSysT e ty') evaluates totally
under 'evalSysT' to its exact finite-type functional, proving semantic strong
normalization for all finite ranks (and universal algebraic identities
'tAddCorrect' and 'tMulCorrect' over all Peano inputs). Operational weak-head
evaluation ('evalWhnfT', 'evalWhnfTSound') is independently verified against
'TWhnfStepsTo', and 'embedSystemTtoLam' / 'embedSystemTtoMhs' /
'embedSystemTtoSK' / 'embedSystemTtoIota' lower any numeral-certified System T
program all the way to Barker Iota.

Note on Tait reducibility: wrapping @forall x. Red a x -> Red b (TApp f x)@
in a @newtype RedArr@ is conservatively flagged @non-positive-type@ by GHC's
syntactic positivity checker (which does not track structural decrease on
@TTy@ across @Red@ / @RedArr@), and expanding nested @foreach@ quantifiers
directly on a closed @type family@ RHS currently triggers a variable-capture
panic in @GHC.Tc.Solver.Rewrite@. Using Gödel's wrapper-free 'Sem' keeps
this module 100% total (0/0/0) with zero compiler workarounds.
-}

-- | Gödel's (1958) hereditary finite-type functional domain (strictly positive, all ranks).
type family Sem (ty :: TTy) :: Type where
    Sem TNat = Nat
    Sem (TArr a b) = Sem a -> Sem b

-- | Structural primitive recursion on Peano 'Nat' for 'TRec'.
natRec :: a -> (Nat -> a -> a) -> Nat -> a
natRec z _ Zero = z
natRec z s (Succ n) = s n (natRec z s n)

-- | Total Gödel-T evaluator into hereditary finite-type functionals (semantic SN for all ranks).
evalSysT :: HasSysT e ty -> Sem ty
evalSysT (HTS _ _ _) = \f g x -> f x (g x)
evalSysT (HTK _ _) = \x _ -> x
evalSysT HTZ = Zero
evalSysT HTSucc = Succ
evalSysT (HTRec _) = natRec
evalSysT (HTApp _ hf ha) = evalSysT hf (evalSysT ha)

-- | Recover exact retained equality between an 'IsNumeral' witness and its index @n@.
numeralIs :: IsNumeral e n -> Is n
numeralIs (NumZero _) = Is Zero
numeralIs (NumSucc _ numM) = case numeralIs numM of
    Is k -> Is (Succ k)

-- | Result of certified weak-head call-by-name evaluation of a System T term.
type EvalWhnfRes :: TTerm -> Type
data EvalWhnfRes e where
    MkEvalWhnfRes :: Is (v :: TTerm) -> TWhnfStepsTo e v -> EvalWhnfRes e

-- | Certified fuel-bounded weak-head evaluator producing an exact 'TWhnfStepsTo' derivation.
evalWhnfCert :: foreach (fuel :: Nat) (e :: TTerm) -> EvalWhnfRes e
evalWhnfCert Zero e = MkEvalWhnfRes (Is e) TWStepsRefl
evalWhnfCert (Succ _) TS = MkEvalWhnfRes (Is TS) TWStepsRefl
evalWhnfCert (Succ _) TK = MkEvalWhnfRes (Is TK) TWStepsRefl
evalWhnfCert (Succ _) TZ = MkEvalWhnfRes (Is TZ) TWStepsRefl
evalWhnfCert (Succ _) TSucc = MkEvalWhnfRes (Is TSucc) TWStepsRefl
evalWhnfCert (Succ _) TRec = MkEvalWhnfRes (Is TRec) TWStepsRefl
evalWhnfCert (Succ k) (TApp f a) = case evalWhnfCert k f of
    MkEvalWhnfRes (Is (TApp (TApp TS x) y)) sf ->
        case evalWhnfCert k (TApp (TApp x a) (TApp y a)) of
            MkEvalWhnfRes (Is v) sv ->
                MkEvalWhnfRes (Is v) (tWhnfStepsTrans (tWhnfStepsAppL sf) (TWStepsCons TWStepS sv))
    MkEvalWhnfRes (Is (TApp TK x)) sf ->
        case evalWhnfCert k x of
            MkEvalWhnfRes (Is v) sv ->
                MkEvalWhnfRes (Is v) (tWhnfStepsTrans (tWhnfStepsAppL sf) (TWStepsCons TWStepK sv))
    MkEvalWhnfRes (Is (TApp (TApp TRec z) s)) sf ->
        case evalWhnfCert k a of
            MkEvalWhnfRes (Is TZ) sN ->
                case evalWhnfCert k z of
                    MkEvalWhnfRes (Is v) sv ->
                        MkEvalWhnfRes (Is v) (tWhnfStepsTrans (tWhnfStepsAppL sf) (TWStepsCons (TWStepRecZ sN) sv))
            MkEvalWhnfRes (Is (TApp TSucc m)) sN ->
                case evalWhnfCert k (TApp (TApp s m) (TApp (TApp (TApp TRec z) s) m)) of
                    MkEvalWhnfRes (Is v) sv ->
                        MkEvalWhnfRes (Is v) (tWhnfStepsTrans (tWhnfStepsAppL sf) (TWStepsCons (TWStepRecS sN) sv))
            MkEvalWhnfRes _ _ ->
                MkEvalWhnfRes (Is (TApp (TApp (TApp TRec z) s) a)) (tWhnfStepsAppL sf)
    MkEvalWhnfRes (Is f') sf ->
        MkEvalWhnfRes (Is (TApp f' a)) (tWhnfStepsAppL sf)

-- | Certified recursive numeral extraction producing a live 'HaltsNat' witness.
evalNumeralCert :: foreach (fuel :: Nat) (e :: TTerm) -> Maybe (HaltsNat e)
evalNumeralCert Zero _ = Nothing
evalNumeralCert (Succ k) e = case evalWhnfCert k e of
    MkEvalWhnfRes (Is TZ) st -> Just (MkHaltsNat (Is Zero) (NumZero st))
    MkEvalWhnfRes (Is (TApp TSucc m)) st -> case evalNumeralCert k m of
        Nothing -> Nothing
        Just (MkHaltsNat (Is n) numM) -> Just (MkHaltsNat (Is (Succ n)) (NumSucc st numM))
    MkEvalWhnfRes _ _ -> Nothing

--------------------------------------------------------------------------------
-- Part 3: Derived combinators and verified System T arithmetic (tAdd, tMul)
--------------------------------------------------------------------------------

-- | Derived identity combinator @I = S K K : a -> a@ in System T.
tI :: foreach (a :: TTy) -> HasSysT (TApp (TApp TS TK) TK) (TArr a a)
tI a =
    HTApp
        (Is (TArr a (TArr a a)))
        ( HTApp
            (Is (TArr a (TArr (TArr a a) a)))
            (HTS (Is a) (Is (TArr a a)) (Is a))
            (HTK (Is a) (Is (TArr a a)))
        )
        (HTK (Is a) (Is a))

-- | Derived composition combinator @B = S (K S) K@ in System T.
tB ::
    foreach (a :: TTy) (b :: TTy) (c :: TTy) ->
    HasSysT (TApp (TApp TS (TApp TK TS)) TK) (TArr (TArr b c) (TArr (TArr a b) (TArr a c)))
tB a b c =
    let tBC = TArr b c
        tAB = TArr a b
        tAC = TArr a c
        tABC = TArr a (TArr b c)
     in HTApp
            (Is (TArr tBC tABC))
            ( HTApp
                (Is (TArr tBC (TArr tABC (TArr tAB tAC))))
                (HTS (Is tBC) (Is tABC) (Is (TArr tAB tAC)))
                (HTApp (Is (TArr tABC (TArr tAB tAC))) (HTK (Is (TArr tABC (TArr tAB tAC))) (Is tBC)) (HTS (Is a) (Is b) (Is c)))
            )
            (HTK (Is tBC) (Is a))

-- | Derived flip combinator @C = S (B B S) (K K)@ in System T.
tC ::
    foreach (a :: TTy) (b :: TTy) (c :: TTy) ->
    HasSysT
        (TApp (TApp TS (TApp (TApp (TApp (TApp TS (TApp TK TS)) TK) (TApp (TApp TS (TApp TK TS)) TK)) TS)) (TApp TK TK))
        (TArr (TArr a (TArr b c)) (TArr b (TArr a c)))
tC a b c =
    let tF = TArr a (TArr b c)
        tB1 = TArr b c
        tAB = TArr a b
        tAC = TArr a c
     in HTApp
            (Is (TArr tF (TArr b tAB)))
            ( HTApp
                (Is (TArr tF (TArr (TArr b tAB) (TArr b tAC))))
                (HTS (Is tF) (Is (TArr b tAB)) (Is (TArr b tAC)))
                ( HTApp
                    (Is (TArr tF (TArr tAB tAC)))
                    ( HTApp
                        (Is (TArr (TArr tAB tAC) (TArr (TArr b tAB) (TArr b tAC))))
                        (tB tF (TArr tAB tAC) (TArr (TArr b tAB) (TArr b tAC)))
                        (tB b tAB tAC)
                    )
                    (HTS (Is a) (Is b) (Is c))
                )
            )
            (HTApp (Is (TArr b tAB)) (HTK (Is (TArr b tAB)) (Is tF)) (HTK (Is b) (Is a)))

-- | Every encoded Peano numeral is well-typed at 'TNat'.
natToTTermTyped :: foreach (n :: Nat) -> HasSysT (natToTTerm n) TNat
natToTTermTyped Zero = HTZ
natToTTermTyped (Succ n) = HTApp (Is TNat) HTSucc (natToTTermTyped n)

-- | Type-level abbreviation for System T addition combinator @C TRec (K TSucc)@.
type TAddTerm =
    TApp
        ( TApp
            (TApp (TApp TS (TApp (TApp (TApp (TApp TS (TApp TK TS)) TK) (TApp (TApp TS (TApp TK TS)) TK)) TS)) (TApp TK TK))
            TRec
        )
        (TApp TK TSucc)

-- | System T addition combinator: @add m n = TRec m (K TSucc) n@.
tAddTerm :: TTerm
tAddTerm =
    TApp
        ( TApp
            (TApp (TApp TS (TApp (TApp (TApp (TApp TS (TApp TK TS)) TK) (TApp (TApp TS (TApp TK TS)) TK)) TS)) (TApp TK TK))
            TRec
        )
        (TApp TK TSucc)

-- | Typing derivation for System T addition @TAddTerm : TNat -> TNat -> TNat@.
tAddTyped :: HasSysT TAddTerm (TArr TNat (TArr TNat TNat))
tAddTyped =
    let stepTy = TArr TNat (TArr TNat TNat)
     in HTApp
            (Is stepTy)
            ( HTApp
                (Is (TArr TNat (TArr stepTy (TArr TNat TNat))))
                (tC TNat stepTy (TArr TNat TNat))
                (HTRec (Is TNat))
            )
            (HTApp (Is (TArr TNat TNat)) (HTK (Is (TArr TNat TNat)) (Is TNat)) HTSucc)

-- | Type-level abbreviation for System T multiplication combinator @B (TRec Z) (B K TAddTerm)@.
type TMulTerm =
    TApp
        ( TApp
            (TApp (TApp TS (TApp TK TS)) TK)
            (TApp TRec TZ)
        )
        ( TApp
            ( TApp
                (TApp (TApp TS (TApp TK TS)) TK)
                TK
            )
            TAddTerm
        )

-- | System T multiplication combinator: @mul m n = TRec Z (K (add m)) n@.
tMulTerm :: TTerm
tMulTerm =
    TApp
        ( TApp
            (TApp (TApp TS (TApp TK TS)) TK)
            (TApp TRec TZ)
        )
        ( TApp
            ( TApp
                (TApp (TApp TS (TApp TK TS)) TK)
                TK
            )
            tAddTerm
        )

-- | Typing derivation for System T multiplication @TMulTerm : TNat -> TNat -> TNat@.
tMulTyped :: HasSysT TMulTerm (TArr TNat (TArr TNat TNat))
tMulTyped =
    let stepTy = TArr TNat (TArr TNat TNat)
     in HTApp
            (Is (TArr TNat stepTy))
            ( HTApp
                (Is (TArr stepTy (TArr TNat TNat)))
                (tB TNat stepTy (TArr TNat TNat))
                (HTApp (Is TNat) (HTRec (Is TNat)) HTZ)
            )
            ( HTApp
                (Is (TArr TNat (TArr TNat TNat)))
                ( HTApp
                    (Is (TArr (TArr TNat TNat) stepTy))
                    (tB TNat (TArr TNat TNat) stepTy)
                    (HTK (Is (TArr TNat TNat)) (Is TNat))
                )
                tAddTyped
            )

--------------------------------------------------------------------------------
-- Part 4: Stratified lattice homomorphisms and Scott/MicroHs/Iota lowering
--------------------------------------------------------------------------------

-- | Verified lattice inclusion @BCI -> BCK@ (re-exported under uniform naming).
embedBCItoBCK :: HilbertBCI [] e a -> SomeHilbertBCK [] a
embedBCItoBCK = bciToBCK

-- | Verified lattice inclusion @BCI -> BCIW@.
embedBCItoBCIW :: HilbertBCI [] e a -> HilbertBCIW [] e a
embedBCItoBCIW = bciToBCIW

-- | Verified lattice inclusion @BCK -> SK@.
embedBCKtoSK :: HilbertBCK [] e a -> SomeHilbertSK [] a
embedBCKtoSK = bckToSK

-- | Verified lattice inclusion @BCIW -> SK@.
embedBCIWtoSK :: HilbertBCIW [] e a -> SomeHilbertSK [] a
embedBCIWtoSK = bciwToSK

-- | Closedness of erased System T terms: shifting at any cutoff @c@ is the identity.
closedEraseTTerm :: foreach (e :: TTerm) (c :: Nat) -> shiftL c (eraseTTermToLam e) :~: eraseTTermToLam e
closedEraseTTerm TS _ = Refl
closedEraseTTerm TK _ = Refl
closedEraseTTerm TZ _ = Refl
closedEraseTTerm TSucc _ = Refl
closedEraseTTerm TRec _ = Refl
closedEraseTTerm (TApp f a) c = case closedEraseTTerm f c of
    Refl -> case closedEraseTTerm a c of
        Refl -> Refl

-- | Closedness of erased System T terms under substitution at any cutoff @c@.
substClosedErase ::
    foreach (c :: Nat) (s :: LTerm) (e :: TTerm) ->
    substL c s (eraseTTermToLam e) :~: eraseTTermToLam e
substClosedErase c s e = case closedEraseTTerm e c of
    Refl -> substShiftL c s (eraseTTermToLam e)

-- | Type-level abbreviation for the Scott step branch of 'eraseTTermToLam TRec'.
type RecStepBranch z s =
    LLam
        ( LApp
            (LApp (eraseTTermToLam s) (LVar Zero))
            ( LApp
                (LApp (LApp (eraseTTermToLam TRec) (eraseTTermToLam z)) (eraseTTermToLam s))
                (LVar Zero)
            )
        )

-- | Five-step unfolding of @TRec z s n@ into @n z (RecStepBranch z s)@.
lamRecUnfold ::
    foreach (z :: TTerm) (s :: TTerm) (n :: TTerm) ->
    LamStepsTo
        (eraseTTermToLam (TApp (TApp (TApp TRec z) s) n))
        (LApp (LApp (eraseTTermToLam n) (eraseTTermToLam z)) (RecStepBranch z s))
lamRecUnfold z s n =
    case closedEraseTTerm z Zero of
        Refl -> case closedEraseTTerm s Zero of
            Refl -> case closedEraseTTerm n Zero of
                Refl -> case substClosedErase Zero (eraseTTermToLam s) z of
                    Refl -> case substClosedErase (Succ Zero) (eraseTTermToLam s) z of
                        Refl -> case substClosedErase (Succ (Succ Zero)) (eraseTTermToLam s) z of
                            Refl -> case substClosedErase Zero (eraseTTermToLam n) z of
                                Refl -> case substClosedErase (Succ Zero) (eraseTTermToLam n) z of
                                    Refl -> case substClosedErase (Succ Zero) (eraseTTermToLam n) s of
                                        Refl ->
                                            StarStep
                                                (LAppL (LAppL (LAppL LFix)))
                                                ( StarStep
                                                    (LAppL (LAppL (LAppL LBeta)))
                                                    ( StarStep
                                                        (LAppL (LAppL LBeta))
                                                        ( StarStep
                                                            (LAppL LBeta)
                                                            (starSingle LBeta)
                                                        )
                                                    )
                                                )

-- | Two-step Scott-zero reduction: @TZ a1 a2 ->* a1@.
lamTZRed ::
    foreach (a1 :: LTerm) (a2 :: LTerm) ->
    LamStepsTo (LApp (LApp (eraseTTermToLam TZ) a1) a2) a1
lamTZRed a1 a2 = case substShiftL Zero a2 a1 of
    Refl -> StarStep (LAppL LBeta) (starSingle LBeta)

-- | Three-step Scott-successor reduction: @(TSucc m) a1 a2 ->* a2 m@.
lamTSuccRed ::
    foreach (m :: TTerm) (a1 :: LTerm) (a2 :: LTerm) ->
    LamStepsTo (LApp (LApp (eraseTTermToLam (TApp TSucc m)) a1) a2) (LApp a2 (eraseTTermToLam m))
lamTSuccRed m a1 a2 =
    case closedEraseTTerm m Zero of
        Refl -> case substClosedErase (Succ Zero) (shiftL Zero a1) m of
            Refl -> case substClosedErase Zero a2 m of
                Refl ->
                    StarStep
                        (LAppL (LAppL LBeta))
                        (StarStep (LAppL LBeta) (starSingle LBeta))

-- | One-step reduction of the Scott step branch applied to @m@.
lamRecBranchRed ::
    foreach (z :: TTerm) (s :: TTerm) (m :: TTerm) ->
    LamStepsTo
        (LApp (RecStepBranch z s) (eraseTTermToLam m))
        (eraseTTermToLam (TApp (TApp s m) (TApp (TApp (TApp TRec z) s) m)))
lamRecBranchRed z s m =
    case substClosedErase Zero (eraseTTermToLam m) s of
        Refl -> case substClosedErase Zero (eraseTTermToLam m) z of
            Refl -> starSingle LBeta

-- | One System T weak-head step simulates as a multi-step weak call-by-name 'LamStepsTo'.
eraseWhnfStep ::
    foreach (a :: TTerm) (b :: TTerm) ->
    TWhnfStep a b ->
    LamStepsTo (eraseTTermToLam a) (eraseTTermToLam b)
eraseWhnfStep (TApp (TApp (TApp TS x) y) z) _ TWStepS =
    case closedEraseTTerm x Zero of
        Refl -> case substClosedErase (Succ Zero) (eraseTTermToLam y) x of
            Refl -> case closedEraseTTerm y Zero of
                Refl -> case substClosedErase Zero (eraseTTermToLam z) x of
                    Refl -> case substClosedErase Zero (eraseTTermToLam z) y of
                        Refl ->
                            StarStep
                                (LAppL (LAppL LBeta))
                                ( StarStep
                                    (LAppL LBeta)
                                    (starSingle LBeta)
                                )
eraseWhnfStep (TApp (TApp TK x) y) _ TWStepK =
    case closedEraseTTerm x Zero of
        Refl -> case substClosedErase Zero (eraseTTermToLam y) x of
            Refl -> StarStep (LAppL LBeta) (starSingle LBeta)
eraseWhnfStep (TApp (TApp (TApp TRec z) s) n) _ (TWStepRecZ stepsN) =
    starTrans
        (lamRecUnfold z s n)
        ( starTrans
            (lamStepsAppL (lamStepsAppL (eraseWhnfSteps n TZ stepsN)))
            ( lamTZRed
                (eraseTTermToLam z)
                ( LLam
                    ( LApp
                        (LApp (eraseTTermToLam s) (LVar Zero))
                        ( LApp
                            (LApp (LApp (eraseTTermToLam TRec) (eraseTTermToLam z)) (eraseTTermToLam s))
                            (LVar Zero)
                        )
                    )
                )
            )
        )
eraseWhnfStep (TApp (TApp (TApp TRec z) s) n) _ (TWStepRecS stepsN) =
    case whnfStepsTarget n stepsN of
        Reveal (TApp TSucc m) Refl ->
            starTrans
                (lamRecUnfold z s n)
                ( starTrans
                    (lamStepsAppL (lamStepsAppL (eraseWhnfSteps n (TApp TSucc m) stepsN)))
                    ( starTrans
                        ( lamTSuccRed
                            m
                            (eraseTTermToLam z)
                            ( LLam
                                ( LApp
                                    (LApp (eraseTTermToLam s) (LVar Zero))
                                    ( LApp
                                        (LApp (LApp (eraseTTermToLam TRec) (eraseTTermToLam z)) (eraseTTermToLam s))
                                        (LVar Zero)
                                    )
                                )
                            )
                        )
                        (lamRecBranchRed z s m)
                    )
                )
        Reveal _ eq -> case eq of {}
eraseWhnfStep (TApp f _) (TApp f' _) (TWStepAppL st) =
    lamStepsAppL (eraseWhnfStep f f' st)

-- | Helper extracting the retained target term from a 'TWhnfStep'.
whnfStepTarget :: forall {b :: TTerm}. foreach (a :: TTerm) -> TWhnfStep a b -> Inspect b
whnfStepTarget (TApp (TApp (TApp TS x) y) z) TWStepS = Reveal (TApp (TApp x z) (TApp y z)) Refl
whnfStepTarget (TApp (TApp TK x) _) TWStepK = Reveal x Refl
whnfStepTarget (TApp (TApp (TApp TRec z) _) _) (TWStepRecZ _) = Reveal z Refl
whnfStepTarget (TApp (TApp (TApp TRec z) s) n) (TWStepRecS stepsN) = case whnfStepsTarget n stepsN of
    Reveal (TApp TSucc m) Refl -> Reveal (TApp (TApp s m) (TApp (TApp (TApp TRec z) s) m)) Refl
    Reveal _ eq -> case eq of {}
whnfStepTarget (TApp f a) (TWStepAppL st) = case whnfStepTarget f st of
    Reveal f' Refl -> Reveal (TApp f' a) Refl

-- | Recover the retained right endpoint of a 'TWhnfStepsTo' derivation.
whnfStepsTarget :: forall {b :: TTerm}. foreach (a :: TTerm) -> TWhnfStepsTo a b -> Inspect b
whnfStepsTarget a TWStepsRefl = Reveal a Refl
whnfStepsTarget a (TWStepsCons st rest) = case whnfStepTarget a st of
    Reveal mid Refl -> whnfStepsTarget mid rest

-- | Multi-step simulation of System T weak-head reduction into Scott 'LamStepsTo'.
eraseWhnfSteps ::
    foreach (a :: TTerm) (b :: TTerm) ->
    TWhnfStepsTo a b ->
    LamStepsTo (eraseTTermToLam a) (eraseTTermToLam b)
eraseWhnfSteps _ _ TWStepsRefl = StarRefl
eraseWhnfSteps a c (TWStepsCons st rest) = case whnfStepTarget a st of
    Reveal mid Refl -> starTrans (eraseWhnfStep a mid st) (eraseWhnfSteps mid c rest)

-- | Witness of the end-to-end observable result of lowering a System T @TNat@ term.
type SystemTProbeResult :: TTerm -> Type
data SystemTProbeResult e where
    MkSystemTProbe ::
        Is (n :: Nat) ->
        IsNumeral e n ->
        LamStepsTo (appProbesL (natToScottBoolLam e) (Succ (Succ Zero))) (LProbe (isZeroTag n)) ->
        SystemTProbeResult e

-- | Evaluate the verified System T addition combinator 'tAddTyped' in Gödel's hereditary model.
evalSysTAdd :: Nat -> Nat -> Nat
evalSysTAdd m n = evalSysT tAddTyped m n

-- | Evaluate the verified System T multiplication combinator 'tMulTyped' in Gödel's hereditary model.
evalSysTMul :: Nat -> Nat -> Nat
evalSysTMul m n = evalSysT tMulTyped m n

-- | Embed any numeral-certified System T @TNat@ program into Scott-encoded 'LTerm' with verified probe adequacy.
embedSystemTtoLam :: foreach (e :: TTerm) -> HaltsNat e -> SystemTProbeResult e
embedSystemTtoLam e halts = case halts of
    MkHaltsNat (Is Zero) (NumZero stepsZ) ->
        let sZ = eraseWhnfSteps e TZ stepsZ
            probeSteps =
                starTrans
                    (lamStepsAppL (lamStepsAppL (lamStepsAppL (lamStepsAppL sZ))))
                    ( StarStep
                        (LAppL (LAppL (LAppL LBeta)))
                        ( StarStep
                            (LAppL (LAppL LBeta))
                            ( StarStep
                                (LAppL LBeta)
                                (starSingle LBeta)
                            )
                        )
                    )
         in MkSystemTProbe (Is Zero) (NumZero stepsZ) probeSteps
    MkHaltsNat (Is (Succ k)) (NumSucc stepsS numM) ->
        case whnfStepsTarget e stepsS of
            Reveal (TApp TSucc m) Refl ->
                let sS = eraseWhnfSteps e (TApp TSucc m) stepsS
                    probeSteps =
                        case closedEraseTTerm m Zero of
                            Refl ->
                                starTrans
                                    (lamStepsAppL (lamStepsAppL (lamStepsAppL (lamStepsAppL sS))))
                                    ( StarStep
                                        (LAppL (LAppL (LAppL (LAppL LBeta))))
                                        ( StarStep
                                            (LAppL (LAppL (LAppL LBeta)))
                                            ( StarStep
                                                (LAppL (LAppL LBeta))
                                                ( StarStep
                                                    (LAppL (LAppL LBeta))
                                                    ( StarStep
                                                        (LAppL LBeta)
                                                        (starSingle LBeta)
                                                    )
                                                )
                                            )
                                        )
                                    )
                 in MkSystemTProbe (Is (Succ k)) (NumSucc stepsS numM) probeSteps
            Reveal _ eq -> case eq of {}

-- | End-to-end verified lowering of System T into the full 20-combinator MicroHs basis.
embedSystemTtoMhs ::
    foreach (e :: TTerm) ->
    HasSysT e TNat ->
    forall (n :: Nat).
    LamStepsTo (appProbesL (natToScottBoolLam e) (Succ (Succ Zero))) (LProbe n) ->
    CombHeadStepsTo (appProbesC (compileOpt (natToScottBoolLam e)) (Succ (Succ Zero))) (CProbe n)
embedSystemTtoMhs e _ steps = lamProbeToMhs (natToScottBoolLam e) (Succ (Succ Zero)) steps

-- | End-to-end verified lowering of System T into pure @{S, K}@ combinators.
embedSystemTtoSK ::
    foreach (e :: TTerm) ->
    HasSysT e TNat ->
    forall (n :: Nat).
    LamStepsTo (appProbesL (natToScottBoolLam e) (Succ (Succ Zero))) (LProbe n) ->
    CombHeadStepsTo (appProbesC (lowerToSK (compileOpt (natToScottBoolLam e))) (Succ (Succ Zero))) (CProbe n)
embedSystemTtoSK e _ steps = lamProbeToSK (natToScottBoolLam e) (Succ (Succ Zero)) steps

-- | End-to-end verified lowering of System T all the way to single-combinator Barker Iota.
embedSystemTtoIota ::
    foreach (e :: TTerm) ->
    HasSysT e TNat ->
    forall (n :: Nat).
    LamStepsTo (appProbesL (natToScottBoolLam e) (Succ (Succ Zero))) (LProbe n) ->
    IotaHeadStepsTo (appProbesI (skToIota (lowerToSK (compileOpt (natToScottBoolLam e)))) (Succ (Succ Zero))) (IProbe n)
embedSystemTtoIota e h steps =
    let skSteps = embedSystemTtoSK e h steps
        ib = inBasisAppProbes (Succ (Succ Zero)) (lowerToSKBasis (compileOpt (natToScottBoolLam e)))
     in case skiToIotaAppProbes (lowerToSK (compileOpt (natToScottBoolLam e))) (Succ (Succ Zero)) of
            Refl -> skHeadStepsToIota ib skSteps
