{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Logical consistency and necessity counterexamples for the standalone
Slice 10a-2 sized calculus.

Primary design authority: Andreas Abel (LMCS 2008, MiniAgda 2010, FICS 2012),
Andreas Abel and Brigitte Pientka (ICFP 2013; JFP 26:e2, 2016), Andreas Abel,
Andrea Vezzosi, and Theo Winterhalter (PACMPL 1(ICFP):33, 2017 — AVW17), and
Agda soundness issues #1201, #1946, #2820, and #3026.

See Note [Standalone Slice 10a-2 sized model vs Slice 10b GHC wiring] and
Note [Three formal necessity counterexamples].
-}
module DHCore.Dep.Sized.Consistency (
    -- * Main logical consistency theorems
    sizedConsistent,
    sizedConsistentCoind,

    -- * Negative signature controls (rejected by checkSizedSig)
    sizedVoidSig (..),
    agda1946Sig (..),
    agda1946Rejected,
    agda1946LtSig (..),
    agda1946LtRejected,
    badPosSig (..),
    badPosRejected,
    badCoindUnguardedSig (..),
    badCoindUnguardedRejected,
    badCoindExSig (..),
    badCoindExRejected,
    badForwardRefSig (..),
    badForwardRefRejected,

    -- * Necessity counterexample 1: Wall 1 (Agda #1201 / #3026, Infty <# Infty)
    BadInftyHasType (..),
    badInftyTerm (..),
    badInftyInhabitsVoid,

    -- * Necessity counterexample 2: Wall 3 (Agda #1946, contravariant inductive)
    BadAgda1946HasType (..),
    badAgda1946Term (..),
    badAgda1946InhabitsVoid,

    -- * Necessity counterexample 3: Wall 6 (symmetric SizeSub / Coercible hazard)
    BadSymSizeSub (..),
    BadSymHasType (..),
    badSymSubTerm (..),
    badSymmetricSubInhabitsVoid,
) where

import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.Sized.Algebra (
    ExtSizeExpr (..),
    SizeConstraint (..),
    SizeCtx,
    SizeExpr (..),
    SizeLe (..),
    SizeLt (..),
    shiftExtSize (..),
    shiftSizeCtx (..),
 )
import DHCore.Dep.Sized.NbE (
    SCanonicalMu (..),
    SCanonicalNu (..),
    sizedCanonicalMu,
    sizedCanonicalNu,
 )
import DHCore.Dep.Sized.Typing (
    SExpr (..),
    SHasType (..),
    STyCtx,
    fixHandleTy (..),
 )
import DHCore.Dep.Sized.Variance (
    MuFieldOk (..),
    MuFieldsOk (..),
    NuFieldOk (..),
    NuFieldsOk (..),
    PosSTy (..),
    SConSpec (..),
    SDecl (..),
    SDeclKind (..),
    SLevel (..),
    SSig,
    STy (..),
    SizeSub (..),
    WfSCon (..),
    WfSCons (..),
    WfSDecl (..),
    WfSDecls (..),
    WfSTy (..),
    WfSTys (..),
    WfSizedSig (..),
    shiftSTySize (..),
    shiftSTysSize (..),
    substSTySize (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Standalone Slice 10a-2 sized model vs Slice 10b GHC wiring]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Slice 10a-2 establishes logical consistency, weak-head normalization, exact
runtime erasure simulation, call-by-need termination, and coinductive
productivity for the standalone AVW17 sized calculus under
"DHCore.Dep.Sized.*". Existing kernel modules
("DHCore.Dep.Syntax", "DHCore.Dep.Typing", "DHCore.Dep.Step",
"DHCore.Dep.Preserve", "DHCore.Dep.Check") and the GHC Core importer
("importer/DHCore/DepImport.hs") remain untouched until Slice 10b connects
this model to GHC's sized-types and System DE Core extensions.

Design authority throughout Slice 10a-2 is Agda's sized-types theory:
  * Andreas Abel (LMCS 2008): semi-continuous sized types and co-continuity at
    the limit ordinal EInfty;
  * Andreas Abel (MiniAgda, PAR 2010; FICS 2012): polarized size variance,
    strict positivity, and mixed inductive-coinductive declarations;
  * Andreas Abel and Brigitte Pientka (ICFP 2013; JFP 2016): well-founded
    sized recursion and guarded coinduction;
  * Andreas Abel, Andrea Vezzosi, and Theo Winterhalter (ICFP 2017, AVW17):
    two-kind Size / ExtSize separation and ordinal-stratified NbE.
-}

{- Note [Three formal necessity counterexamples]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each counterexample below weakens exactly one soundness wall while keeping
every other rule intact, and constructs a total closed derivation inhabiting
the empty inductive type @Void@ (@STMu Zero EInfty []@ in 'sizedVoidSig'):

  1. Wall 1 ('BadInftyHasType', 'badInftyInhabitsVoid'): adding a rule
     allowing @EInfty <# EInfty@ (violating the two-kind @Size@ / @ExtSize@
     split, Agda #1201 and #3026) lets 'SEFixSize' call its own handle at
     @EInfty <# EInfty@ to inhabit @Void@.
  2. Wall 3 ('BadAgda1946HasType', 'badAgda1946InhabitsVoid'): treating a
     contravariant inductive declaration @T i = MkT (forall j < i. Void)@ as
     covariant (@T Size0 <: T (SizeUp Size0)@, Agda #1946) lifts the valid
     vacuous inhabitant @MkT (\j lt -> absurdSize lt) :: T Size0@ to
     @T (SizeUp Size0)@ and applies it to @Size0 <# SizeUp Size0@ to inhabit
     @Void@.
  3. Wall 6 ('BadSymHasType', 'badSymmetricSubInhabitsVoid'): adding a
     symmetry rule 'BadSubSym' to 'SizeSub' (the @Coercible@ phantom-role
     hazard) flips the valid contravariant subtyping
     @Delayed (SizeUp Size0) Void <: Delayed Size0 Void@ to
     @Delayed Size0 Void <: Delayed (SizeUp Size0) Void@, lifts the vacuous
     delay @SEDelay SEAbsurdSize :: Delayed Size0 Void@, and forces it at
     @Size0 <# SizeUp Size0@ to inhabit @Void@.
-}

--------------------------------------------------------------------------------
-- Main logical consistency theorems
--------------------------------------------------------------------------------

{- | Logical consistency: no closed well-typed expression (at either 'SL0' or
'SL1') inhabits an empty inductive sized datatype at any size @s@.
-}
sizedConsistent ::
    foreach (sig :: SSig) (lvl :: SLevel) (d :: Nat) (s :: ExtSizeExpr) (e :: SExpr) ->
    WfSizedSig sig ->
    Lookup sig d (MkSDecl InductiveDecl Zero []) ->
    SHasType sig [] Zero [] lvl e (STMu d s []) ->
    a
sizedConsistent sig lvl d s e ws ld deriv =
    case sizedCanonicalMu sig lvl d [] s [] e ws ld deriv of
        MkSCanonicalMu _ _ _ _ lc _ -> case lc of {}

{- | Coinductive logical consistency: no closed well-typed expression (at either
'SL0' or 'SL1') inhabits an empty coinductive sized datatype at any size @s@.
-}
sizedConsistentCoind ::
    foreach (sig :: SSig) (lvl :: SLevel) (d :: Nat) (s :: ExtSizeExpr) (e :: SExpr) ->
    WfSizedSig sig ->
    Lookup sig d (MkSDecl CoinductiveDecl Zero []) ->
    SHasType sig [] Zero [] lvl e (STNu d s []) ->
    a
sizedConsistentCoind sig lvl d s e ws ld deriv =
    case sizedCanonicalNu sig lvl d [] s [] e ws ld deriv of
        MkSCanonicalNu _ _ _ lc _ -> case lc of {}

--------------------------------------------------------------------------------
-- Negative signature controls (rejected by checkSizedSig)
--------------------------------------------------------------------------------

-- | Minimal signature containing only the empty inductive type @Void@ at index 0.
sizedVoidSig :: SSig
sizedVoidSig = MkSDecl InductiveDecl Zero [] : []

{- | Agda #1946 contravariant-inductive control: a coinductive @Stream@ at
index 0 followed by an inductive type at index 1 storing @Stream j Nat@
contravariantly in its existential size @j@. Rejected by 'MFBaseEx' variance.
-}
agda1946Sig :: SSig
agda1946Sig =
    MkSDecl
        CoinductiveDecl
        (Succ Zero)
        ( MkSCon
            False
            ( STVar Zero
                : STDelayed (EFin (SVar Zero)) (STNu Zero (EFin (SVar Zero)) (STVar Zero : []))
                : []
            )
            : []
        )
        : MkSDecl
            InductiveDecl
            Zero
            ( MkSCon
                True
                (STNu Zero (EFin (SVar Zero)) (STNat : []) : [])
                : []
            )
        : []

-- | Proof that 'agda1946Sig' has no 'WfSizedSig' derivation (contravariant inductive).
agda1946Rejected :: WfSizedSig agda1946Sig -> a
agda1946Rejected (MkWfSizedSig (WfSDeclsCons _ (WfSDeclsCons (WfSDecl (WfSConsCons (WfSMuCon (MFsCons (MFBaseEx eqCov _) _)) _)) _))) =
    case eqCov of {}

{- | Direct Agda #1946 signature control: an inductive type at index 1 with
constructor field @forall j < i. Void@. Rejected by 'PosSTy' / 'MuFieldOk'.
-}
agda1946LtSig :: SSig
agda1946LtSig =
    MkSDecl InductiveDecl Zero []
        : MkSDecl
            InductiveDecl
            Zero
            ( MkSCon
                False
                (STAllSize (STLtArr (SVar Zero) (EFin (SVar (Succ Zero))) (STMu Zero EInfty [])) : [])
                : []
            )
        : []

-- | Proof that 'agda1946LtSig' has no 'WfSizedSig' derivation.
agda1946LtRejected :: WfSizedSig agda1946LtSig -> a
agda1946LtRejected (MkWfSizedSig (WfSDeclsCons _ (WfSDeclsCons (WfSDecl (WfSConsCons (WfSMuCon (MFsCons (MFBase pf) _)) _)) _))) =
    case pf of {}

-- | Non-positive inductive signature: @data Bad i = Mk (Bad j -> Nat)@.
badPosSig :: SSig
badPosSig =
    MkSDecl
        InductiveDecl
        Zero
        ( MkSCon
            True
            (STArr (STMu Zero (EFin (SVar Zero)) []) STNat : [])
            : []
        )
        : []

-- | Proof that non-positive 'badPosSig' has no 'WfSizedSig' derivation.
badPosRejected :: WfSizedSig badPosSig -> a
badPosRejected (MkWfSizedSig (WfSDeclsCons (WfSDecl (WfSConsCons (WfSMuCon (MFsCons mf _)) _)) _)) = case mf of
    MFBaseEx _ (PSTArr (PSTMu lt _ _ _ _) _) -> case lt of {}
    MFArr (PSTMu lt _ _ _ _) _ -> case lt of {}

-- | Unguarded coinductive signature: @codata Bad i = Mk (Bad i)@ without 'STDelayed'.
badCoindUnguardedSig :: SSig
badCoindUnguardedSig =
    MkSDecl
        CoinductiveDecl
        Zero
        ( MkSCon
            False
            (STNu Zero (EFin (SVar Zero)) [] : [])
            : []
        )
        : []

-- | Proof that unguarded coinductive 'badCoindUnguardedSig' has no 'WfSizedSig' derivation.
badCoindUnguardedRejected :: WfSizedSig badCoindUnguardedSig -> a
badCoindUnguardedRejected (MkWfSizedSig (WfSDeclsCons (WfSDecl (WfSConsCons (WfSNuCon (NFsCons (NFBase _ (PSTNu lt _ _ _ _)) _)) _)) _)) =
    case lt of {}

-- | Coinductive constructor illegally marked existential (@hasEx = True@).
badCoindExSig :: SSig
badCoindExSig =
    MkSDecl
        CoinductiveDecl
        Zero
        ( MkSCon
            True
            (STNat : [])
            : []
        )
        : []

-- | Proof that existential coinductive 'badCoindExSig' has no 'WfSizedSig' derivation.
badCoindExRejected :: WfSizedSig badCoindExSig -> a
badCoindExRejected (MkWfSizedSig (WfSDeclsCons (WfSDecl (WfSConsCons wfc _)) _)) = case wfc of {}

-- | Forward declaration reference breaking acyclic declaration ordering.
badForwardRefSig :: SSig
badForwardRefSig =
    MkSDecl InductiveDecl Zero (MkSCon False (STMu (Succ Zero) EInfty [] : []) : [])
        : MkSDecl InductiveDecl Zero []
        : []

-- | Proof that forward-referencing 'badForwardRefSig' has no 'WfSizedSig' derivation.
badForwardRefRejected :: WfSizedSig badForwardRefSig -> a
badForwardRefRejected (MkWfSizedSig (WfSDeclsCons (WfSDecl (WfSConsCons (WfSMuCon (MFsCons (MFBase (PSTMu lt _ _ _ _)) _)) _)) _)) =
    case lt of {}

--------------------------------------------------------------------------------
-- Necessity counterexample 1: Wall 1 (Agda #1201 / #3026, Infty <# Infty)
--------------------------------------------------------------------------------

{- | Hypothetical broken typing judgment that embeds 'SHasType' and adds ONE
unsound rule ('BadInftyFixSelf') permitting 'SEFixSize' to instantiate its own
recursive handle at @EInfty <# EInfty@ (Agda #1201 / #3026).
-}
type BadInftyHasType :: SSig -> SizeCtx -> Nat -> STyCtx -> SExpr -> STy -> Type
data BadInftyHasType sig sctx tvCount g e a where
    BadInftyLift ::
        SHasType sig sctx tvCount g SL0 e a ->
        BadInftyHasType sig sctx tvCount g e a
    BadInftyFix ::
        WfSTy sig tvCount SL0 bodyTy ->
        BadInftyHasType sig (shiftSizeCtx Zero sctx) tvCount (fixHandleTy bodyTy : shiftSTysSize Zero g) body bodyTy ->
        BadInftyHasType sig sctx tvCount g (SEFixSize body) (STAllSize bodyTy)
    BadInftySelfCall ::
        forall sig sctx tvCount g x.
        foreach (bodyTy :: STy) ->
        Lookup g x (fixHandleTy bodyTy) ->
        BadInftyHasType sig sctx tvCount g (SELtApp (SESApp (SEVar x))) (substSTySize Zero Size0 (shiftSTySize (Succ Zero) bodyTy))
    BadInftyInstInfty ::
        BadInftyHasType sig sctx tvCount g f (STAllSize bodyTy) ->
        BadInftyHasType sig sctx tvCount g (SESApp f) bodyTy

-- | Closed self-looping term exploiting @EInfty <# EInfty@ to inhabit @Void@.
badInftyTerm :: SExpr
badInftyTerm = SESApp (SEFixSize (SELtApp (SESApp (SEVar Zero))))

-- | Formal derivation showing that allowing @EInfty <# EInfty@ inhabits @Void@.
badInftyInhabitsVoid :: BadInftyHasType sizedVoidSig [] Zero [] badInftyTerm (STMu Zero EInfty [])
badInftyInhabitsVoid =
    BadInftyInstInfty
        ( BadInftyFix
            (WfSTMu LHere Refl WfSTysNil)
            (BadInftySelfCall (STMu Zero EInfty []) LHere)
        )

--------------------------------------------------------------------------------
-- Necessity counterexample 2: Wall 3 (Agda #1946, contravariant inductive)
--------------------------------------------------------------------------------

{- | Hypothetical broken typing judgment that adds ONE contravariant inductive
type @T s = MkT (forall j < s. Void)@ (Agda #1946) together with broken
covariant subtyping @T Size0 <: T (SizeUp Size0)@.
-}
type BadAgda1946HasType :: SSig -> SizeCtx -> STyCtx -> SExpr -> STy -> Type
data BadAgda1946HasType sig sctx g e a where
    Bad1946Lift ::
        SHasType sig sctx Zero g SL0 e a ->
        BadAgda1946HasType sig sctx g e a
    Bad1946MkT ::
        BadAgda1946HasType sig sctx g e (STAllSize (STLtArr (SVar Zero) (shiftExtSize Zero s) (STMu Zero EInfty []))) ->
        BadAgda1946HasType sig sctx g (SECon (Succ Zero) Zero False (e : [])) (STMu (Succ Zero) s [])
    Bad1946UnT ::
        BadAgda1946HasType sig sctx g e (STMu (Succ Zero) s []) ->
        BadAgda1946HasType sig sctx g (SECase e (SELam (SEVar Zero) : [])) (STAllSize (STLtArr (SVar Zero) (shiftExtSize Zero s) (STMu Zero EInfty [])))
    Bad1946CovariantT ::
        SizeLe sctx s1 s2 ->
        BadAgda1946HasType sig sctx g e (STMu (Succ Zero) s1 []) ->
        BadAgda1946HasType sig sctx g (SECoerceSize e) (STMu (Succ Zero) s2 [])
    Bad1946SApp ::
        forall sig sctx g f b.
        foreach (r :: SizeExpr) ->
        BadAgda1946HasType sig sctx g f (STAllSize b) ->
        BadAgda1946HasType sig sctx g (SESApp f) (substSTySize Zero r b)
    Bad1946LtApp ::
        SizeLt sctx i s ->
        BadAgda1946HasType sig sctx g f (STLtArr i s b) ->
        BadAgda1946HasType sig sctx g (SELtApp f) b

-- | Closed Agda #1946 term coercing @T Size0@ up to @T (SizeUp Size0)@ and eliminating @Void@.
badAgda1946Term :: SExpr
badAgda1946Term =
    SELtApp
        ( SESApp
            ( SECase
                (SECoerceSize (SECon (Succ Zero) Zero False (SESLam (SELtLam SEAbsurdSize) : [])))
                (SELam (SEVar Zero) : [])
            )
        )

-- | Formal derivation showing that Agda #1946's contravariant inductive inhabits @Void@.
badAgda1946InhabitsVoid :: BadAgda1946HasType sizedVoidSig [] [] badAgda1946Term (STMu Zero EInfty [])
badAgda1946InhabitsVoid =
    Bad1946LtApp
        (SUpLt :: SizeLt [] Size0 (EFin (SizeUp Size0)))
        ( Bad1946SApp
            Size0
            ( Bad1946UnT
                ( Bad1946CovariantT
                    (SLtToLe SUpLt)
                    ( Bad1946MkT
                        ( Bad1946Lift
                            ( STySLam
                                ( STyLtLam
                                    (STyAbsurdSize (SVar Zero) (SLtHyp LHere) (WfSTMu LHere Refl WfSTysNil))
                                )
                            )
                        )
                    )
                )
            )
        )

--------------------------------------------------------------------------------
-- Necessity counterexample 3: Wall 6 (symmetric SizeSub / Coercible hazard)
--------------------------------------------------------------------------------

{- | Hypothetical broken subtyping relation extending our real 'SizeSub' with
ONE symmetry rule ('BadSubSym'), modelling the hazard of exposing sized
coercions through a symmetric relation such as @Coercible@.
-}
type BadSymSizeSub :: SSig -> SizeCtx -> STy -> STy -> Type
data BadSymSizeSub sig ctx a b where
    BadSymEmbed :: SizeSub sig ctx Zero SL0 a b -> BadSymSizeSub sig ctx a b
    BadSubSym :: BadSymSizeSub sig ctx a b -> BadSymSizeSub sig ctx b a

{- | Hypothetical broken typing judgment extending 'SHasType' with coercions
along 'BadSymSizeSub' and forcing a coerced 'STDelayed' term.
-}
type BadSymHasType :: SSig -> SizeCtx -> STyCtx -> SExpr -> STy -> Type
data BadSymHasType sig sctx g e a where
    BadSymLift ::
        SHasType sig sctx Zero g SL0 e a ->
        BadSymHasType sig sctx g e a
    BadSymCoerce ::
        BadSymSizeSub sig sctx a b ->
        BadSymHasType sig sctx g e a ->
        BadSymHasType sig sctx g (SECoerceSize e) b
    BadSymForce ::
        forall sig sctx g s e b.
        foreach (j :: SizeExpr) ->
        SizeLt sctx j s ->
        BadSymHasType sig sctx g e (STDelayed s b) ->
        BadSymHasType sig sctx g (SEForce e) (substSTySize Zero j b)

-- | Closed term coercing @Delayed Size0 Void@ to @Delayed (SizeUp Size0) Void@ and forcing at @Size0 <# SizeUp Size0@.
badSymSubTerm :: SExpr
badSymSubTerm = SEForce (SECoerceSize (SEDelay SEAbsurdSize))

-- | Formal derivation showing that adding symmetry to 'SizeSub' inhabits @Void@.
badSymmetricSubInhabitsVoid :: BadSymHasType sizedVoidSig [] [] badSymSubTerm (STMu Zero EInfty [])
badSymmetricSubInhabitsVoid =
    BadSymForce
        Size0
        (SUpLt :: SizeLt [] Size0 (EFin (SizeUp Size0)))
        ( BadSymCoerce
            ( BadSubSym
                ( BadSymEmbed
                    ( SubDelay
                        (SLtToLe SUpLt)
                        SubRefl
                    )
                )
            )
            ( BadSymLift
                ( STyDelay
                    (STyAbsurdSize (SVar Zero) (SLtHyp LHere) (WfSTMu LHere Refl WfSTysNil))
                )
            )
        )
