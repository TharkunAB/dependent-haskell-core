{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Machine-checked soundness and completeness of the Cantor-coded Hilbert
First-Order Logic contradiction enumerator ("DHCore.Dep.Hilbert.EnumeratorSyntax")
for Busy Beaver / Gödel consistency bounds (@BB_BLC(PA)@, @BB_BLC(ZF)@,
@BB_iota(PA)@, @BB_iota(ZF)@):

  * Soundness and reflexivity of FOL term/formula equality ('eqFTermSound',
    'eqFFormSound', 'eqFTermRefl', 'eqFFormRefl').
  * Declarative Hilbert First-Order Logic judgment ('DerivesFOL') covering
    classical logic, equality, Peano Arithmetic (@PA@ with induction scheme),
    Zermelo-Fraenkel Set Theory (@ZF@ with separation and replacement schemes),
    and the inconsistent demo theory.
  * Machine-checked soundness ('checkFOLProofSound') and completeness
    ('derivesFOLToProof') of 'checkFOLProof'.
  * Exact Cantor left-inverses ('decodeEncodeFOLTerm', 'decodeEncodeFOLForm',
    'decodeEncodeFOLProof').
  * Two-way contradiction enumeration equivalence:
      - 'haltsAtSound': @haltsAt th n == True -> DerivesFOL th FBot@
      - 'haltsAtComplete': @DerivesFOL th FBot -> exists n. haltsAt th n == True@
  * Compile-time halting witness 'inconsistentHaltsAt5' showing the inconsistent
    theory @{0 = 0, (0 = 0) -> Bot}@ halts at Cantor index @5@.

See Note [Two-way contradiction enumeration and Busy Beaver thresholds].
-}
module DHCore.Dep.Hilbert.Enumerator (
    -- * FOL equality soundness and reflexivity
    eqFTermSound,
    eqFFormSound,
    eqFTermRefl,
    eqFFormRefl,

    -- * Declarative Hilbert First-Order Logic derivability
    LookupFForm (..),
    DerivesFOL (..),
    lookupFFormSound,
    lookupFFormComplete,
    checkFOLProofSound,
    CheckedFOLProof (..),
    derivesFOLToProof,

    -- * Exact Cantor left-inverses for FOLTerm, FOLForm, and FOLProof
    decodeFOLTermAtFuel,
    decodeEncodeFOLTerm,
    decodeFOLFormAtFuel,
    decodeEncodeFOLForm,
    decodeFOLProofAtFuel,
    decodeEncodeFOLProof,

    -- * Two-way contradiction enumeration equivalence (halting <=> inconsistent)
    haltsAtSound,
    SomeHaltingIndex (..),
    haltsAtComplete,

    -- * Compile-time halting witness on ThInconsistent
    inconsistentHaltsAt5,
    inconsistentDerivesBot,
) where

import DHCore.Arith (LE (..), leSuccR, leTrans)
import DHCore.Dep.Hilbert.Cantor (lePairL, lePairR, unpairPair)
import DHCore.Dep.Hilbert.CantorSyntax (fst2 (..), pair (..), snd2 (..), unpair (..))
import DHCore.Dep.Hilbert.EnumeratorSyntax (
    FOLForm (..),
    FOLProof (..),
    FOLTerm (..),
    TheoryTag (..),
    checkFOLGen (..),
    checkFOLMP (..),
    checkFOLMPArgs (..),
    checkFOLProof (..),
    checkFOLTheoryAx (..),
    checkPAInd (..),
    checkZFRep (..),
    checkZFSep (..),
    decodeFOLForm (..),
    decodeFOLFormAt (..),
    decodeFOLFormTag (..),
    decodeFOLProof (..),
    decodeFOLProofAt (..),
    decodeFOLProofTag (..),
    decodeFOLTerm (..),
    decodeFOLTermAt (..),
    decodeFOLTermTag (..),
    encodeFOLForm (..),
    encodeFOLProof (..),
    encodeFOLTerm (..),
    eqFForm (..),
    eqFTerm (..),
    haltsAt (..),
    isJustFBot (..),
    lookupFForm (..),
    paInductionSchema (..),
    shiftFForm (..),
    substFForm (..),
    theoryAxiomList (..),
    zfReplacementSchema (..),
    zfSeparationSchema (..),
 )
import DHCore.Dep.Hilbert.Syntax (andBool (..))
import DHCore.Dep.Sig (Is (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Nat.Order.Dependent (leRefl)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Two-way contradiction enumeration and Busy Beaver thresholds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
For any first-order theory @th@ ('ThInconsistent', 'ThPA', 'ThZF'), the
Cantor-coded enumerator tests @haltsAt th 0, haltsAt th 1, ...@ sequentially:

  * 'haltsAtSound' guarantees no false positives: if @haltsAt th n == True@,
    then @DerivesFOL th FBot@ is inhabited (theory @th@ is genuinely
    inconsistent).
  * 'haltsAtComplete' guarantees no false negatives: if @DerivesFOL th FBot@
    is inhabited, then @encodeFOLProof@ produces a concrete Cantor index @n@
    with @haltsAt th n == True@ (so the dovetailing search terminates at or
    before step @n@).

Therefore, assuming @Con(PA)@ (resp. @Con(ZF)@), the compiled BLC / Barker
Iota / MicroHs search program for 'ThPA' (resp. 'ThZF') does not halt, yet
@PA@ (resp. @ZF@) cannot prove its non-halting by Gödel's Second
Incompleteness Theorem. Its compiled bit length gives an explicit, verified
upper bound on the Busy Beaver unprovability threshold @BB_BLC(PA)@,
@BB_BLC(ZF)@, @BB_iota(PA)@, and @BB_iota(ZF)@.
-}

reveal :: foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

eqNatSound :: foreach (x :: Nat) (y :: Nat) -> eqNat x y :~: True -> x :~: y
eqNatSound Zero Zero _ = Refl
eqNatSound (Succ x) (Succ y) eq = case eqNatSound x y eq of Refl -> Refl
eqNatSound Zero (Succ _) eq = case eq of {}
eqNatSound (Succ _) Zero eq = case eq of {}

eqNatRefl :: foreach (x :: Nat) -> eqNat x x :~: True
eqNatRefl Zero = Refl
eqNatRefl (Succ x) = eqNatRefl x

andBoolSound :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> Tuple2 (a :~: True) (b :~: True)
andBoolSound True True _ = (Refl, Refl)
andBoolSound True False eq = case eq of {}
andBoolSound False _ eq = case eq of {}

--------------------------------------------------------------------------------
-- Part 1: FOL equality soundness and reflexivity
--------------------------------------------------------------------------------

-- | Soundness of 'eqFTerm'.
eqFTermSound :: foreach (t1 :: FOLTerm) (t2 :: FOLTerm) -> eqFTerm t1 t2 :~: True -> t1 :~: t2
eqFTermSound (FTVar x) (FTVar y) eq = case eqNatSound x y eq of Refl -> Refl
eqFTermSound FTZero FTZero _ = Refl
eqFTermSound (FTSucc a) (FTSucc b) eq = case eqFTermSound a b eq of Refl -> Refl
eqFTermSound (FTAdd a1 b1) (FTAdd a2 b2) eq = case andBoolSound (eqFTerm a1 a2) (eqFTerm b1 b2) eq of
    (eqA, eqB) -> case eqFTermSound a1 a2 eqA of
        Refl -> case eqFTermSound b1 b2 eqB of Refl -> Refl
eqFTermSound (FTMul a1 b1) (FTMul a2 b2) eq = case andBoolSound (eqFTerm a1 a2) (eqFTerm b1 b2) eq of
    (eqA, eqB) -> case eqFTermSound a1 a2 eqA of
        Refl -> case eqFTermSound b1 b2 eqB of Refl -> Refl
eqFTermSound (FTVar _) FTZero eq = case eq of {}
eqFTermSound (FTVar _) (FTSucc _) eq = case eq of {}
eqFTermSound (FTVar _) (FTAdd _ _) eq = case eq of {}
eqFTermSound (FTVar _) (FTMul _ _) eq = case eq of {}
eqFTermSound FTZero (FTVar _) eq = case eq of {}
eqFTermSound FTZero (FTSucc _) eq = case eq of {}
eqFTermSound FTZero (FTAdd _ _) eq = case eq of {}
eqFTermSound FTZero (FTMul _ _) eq = case eq of {}
eqFTermSound (FTSucc _) (FTVar _) eq = case eq of {}
eqFTermSound (FTSucc _) FTZero eq = case eq of {}
eqFTermSound (FTSucc _) (FTAdd _ _) eq = case eq of {}
eqFTermSound (FTSucc _) (FTMul _ _) eq = case eq of {}
eqFTermSound (FTAdd _ _) (FTVar _) eq = case eq of {}
eqFTermSound (FTAdd _ _) FTZero eq = case eq of {}
eqFTermSound (FTAdd _ _) (FTSucc _) eq = case eq of {}
eqFTermSound (FTAdd _ _) (FTMul _ _) eq = case eq of {}
eqFTermSound (FTMul _ _) (FTVar _) eq = case eq of {}
eqFTermSound (FTMul _ _) FTZero eq = case eq of {}
eqFTermSound (FTMul _ _) (FTSucc _) eq = case eq of {}
eqFTermSound (FTMul _ _) (FTAdd _ _) eq = case eq of {}

-- | Soundness of 'eqFForm'.
eqFFormSound :: foreach (a1 :: FOLForm) (a2 :: FOLForm) -> eqFForm a1 a2 :~: True -> a1 :~: a2
eqFFormSound FBot FBot _ = Refl
eqFFormSound (FEq t1 u1) (FEq t2 u2) eq = case andBoolSound (eqFTerm t1 t2) (eqFTerm u1 u2) eq of
    (eqT, eqU) -> case eqFTermSound t1 t2 eqT of
        Refl -> case eqFTermSound u1 u2 eqU of Refl -> Refl
eqFFormSound (FMem t1 u1) (FMem t2 u2) eq = case andBoolSound (eqFTerm t1 t2) (eqFTerm u1 u2) eq of
    (eqT, eqU) -> case eqFTermSound t1 t2 eqT of
        Refl -> case eqFTermSound u1 u2 eqU of Refl -> Refl
eqFFormSound (FImp a1 b1) (FImp a2 b2) eq = case andBoolSound (eqFForm a1 a2) (eqFForm b1 b2) eq of
    (eqA, eqB) -> case eqFFormSound a1 a2 eqA of
        Refl -> case eqFFormSound b1 b2 eqB of Refl -> Refl
eqFFormSound (FAll a1) (FAll a2) eq = case eqFFormSound a1 a2 eq of Refl -> Refl
eqFFormSound FBot (FEq _ _) eq = case eq of {}
eqFFormSound FBot (FMem _ _) eq = case eq of {}
eqFFormSound FBot (FImp _ _) eq = case eq of {}
eqFFormSound FBot (FAll _) eq = case eq of {}
eqFFormSound (FEq _ _) FBot eq = case eq of {}
eqFFormSound (FEq _ _) (FMem _ _) eq = case eq of {}
eqFFormSound (FEq _ _) (FImp _ _) eq = case eq of {}
eqFFormSound (FEq _ _) (FAll _) eq = case eq of {}
eqFFormSound (FMem _ _) FBot eq = case eq of {}
eqFFormSound (FMem _ _) (FEq _ _) eq = case eq of {}
eqFFormSound (FMem _ _) (FImp _ _) eq = case eq of {}
eqFFormSound (FMem _ _) (FAll _) eq = case eq of {}
eqFFormSound (FImp _ _) FBot eq = case eq of {}
eqFFormSound (FImp _ _) (FEq _ _) eq = case eq of {}
eqFFormSound (FImp _ _) (FMem _ _) eq = case eq of {}
eqFFormSound (FImp _ _) (FAll _) eq = case eq of {}
eqFFormSound (FAll _) FBot eq = case eq of {}
eqFFormSound (FAll _) (FEq _ _) eq = case eq of {}
eqFFormSound (FAll _) (FMem _ _) eq = case eq of {}
eqFFormSound (FAll _) (FImp _ _) eq = case eq of {}

-- | Reflexivity of 'eqFTerm'.
eqFTermRefl :: foreach (t :: FOLTerm) -> eqFTerm t t :~: True
eqFTermRefl (FTVar x) = eqNatRefl x
eqFTermRefl FTZero = Refl
eqFTermRefl (FTSucc t) = eqFTermRefl t
eqFTermRefl (FTAdd a b) = case eqFTermRefl a of Refl -> eqFTermRefl b
eqFTermRefl (FTMul a b) = case eqFTermRefl a of Refl -> eqFTermRefl b

-- | Reflexivity of 'eqFForm'.
eqFFormRefl :: foreach (f :: FOLForm) -> eqFForm f f :~: True
eqFFormRefl FBot = Refl
eqFFormRefl (FEq t u) = case eqFTermRefl t of Refl -> eqFTermRefl u
eqFFormRefl (FMem t u) = case eqFTermRefl t of Refl -> eqFTermRefl u
eqFFormRefl (FImp a b) = case eqFFormRefl a of Refl -> eqFFormRefl b
eqFFormRefl (FAll a) = eqFFormRefl a

--------------------------------------------------------------------------------
-- Part 2: Declarative Hilbert FOL derivability, soundness, and completeness
--------------------------------------------------------------------------------

-- | Positional membership in a finite FOL axiom list.
type LookupFForm :: List FOLForm -> Nat -> FOLForm -> Type
data LookupFForm fs i f where
    LFFHere :: LookupFForm (f : fs) Zero f
    LFFThere :: LookupFForm fs i f -> LookupFForm (f0 : fs) (Succ i) f

-- | Soundness of 'lookupFForm'.
lookupFFormSound ::
    foreach (i :: Nat) (fs :: List FOLForm) (f :: FOLForm) ->
    lookupFForm i fs :~: Just f ->
    LookupFForm fs i f
lookupFFormSound _ [] _ eq = case eq of {}
lookupFFormSound Zero (_ : _) _ Refl = LFFHere
lookupFFormSound (Succ i) (_ : fs) f eq = LFFThere (lookupFFormSound i fs f eq)

-- | Completeness of 'lookupFForm'.
lookupFFormComplete ::
    forall (fs :: List FOLForm) (i :: Nat) (f :: FOLForm).
    LookupFForm fs i f ->
    lookupFForm i fs :~: Just f
lookupFFormComplete LFFHere = Refl
lookupFFormComplete (LFFThere rest) = lookupFFormComplete rest

-- | Declarative classical Hilbert First-Order Logic derivability in theory @th@.
type DerivesFOL :: TheoryTag -> FOLForm -> Type
data DerivesFOL th phi where
    DFAxTheory :: Is (i :: Nat) -> LookupFForm (theoryAxiomList th) i phi -> DerivesFOL th phi
    DFAxPAInd :: Is (phi :: FOLForm) -> DerivesFOL ThPA (paInductionSchema phi)
    DFAxZFSep :: Is (phi :: FOLForm) -> DerivesFOL ThZF (zfSeparationSchema phi)
    DFAxZFRep :: Is (phi :: FOLForm) -> DerivesFOL ThZF (zfReplacementSchema phi)
    DFAxK :: Is (a :: FOLForm) -> Is (b :: FOLForm) -> DerivesFOL th (FImp a (FImp b a))
    DFAxS ::
        Is (a :: FOLForm) ->
        Is (b :: FOLForm) ->
        Is (c :: FOLForm) ->
        DerivesFOL th (FImp (FImp a (FImp b c)) (FImp (FImp a b) (FImp a c)))
    DFAxDNE :: Is (a :: FOLForm) -> DerivesFOL th (FImp (FImp (FImp a FBot) FBot) a)
    DFAxUI :: Is (phi :: FOLForm) -> Is (t :: FOLTerm) -> DerivesFOL th (FImp (FAll phi) (substFForm Zero t phi))
    DFAxAllImp :: Is (a :: FOLForm) -> Is (b :: FOLForm) -> DerivesFOL th (FImp (FAll (FImp a b)) (FImp (FAll a) (FAll b)))
    DFAxAllVac :: Is (a :: FOLForm) -> DerivesFOL th (FImp a (FAll (shiftFForm Zero a)))
    DFAxEqRefl :: DerivesFOL th (FAll (FEq (FTVar Zero) (FTVar Zero)))
    DFAxEqSym ::
        DerivesFOL th (FAll (FAll (FImp (FEq (FTVar (Succ Zero)) (FTVar Zero)) (FEq (FTVar Zero) (FTVar (Succ Zero))))))
    DFAxEqTrans ::
        DerivesFOL
            th
            ( FAll
                ( FAll
                    ( FAll
                        ( FImp
                            (FEq (FTVar (Succ (Succ Zero))) (FTVar (Succ Zero)))
                            (FImp (FEq (FTVar (Succ Zero)) (FTVar Zero)) (FEq (FTVar (Succ (Succ Zero))) (FTVar Zero)))
                        )
                    )
                )
            )
    DFAxEqCong ::
        Is (phi :: FOLForm) ->
        Is (t :: FOLTerm) ->
        Is (u :: FOLTerm) ->
        DerivesFOL th (FImp (FEq t u) (FImp (substFForm Zero t phi) (substFForm Zero u phi)))
    DFMP :: Is (a :: FOLForm) -> DerivesFOL th (FImp a b) -> DerivesFOL th a -> DerivesFOL th b
    DFGen :: DerivesFOL th a -> DerivesFOL th (FAll a)

checkFOLMPArgsSound ::
    forall (th :: TheoryTag).
    foreach (a :: FOLForm) (b :: FOLForm) (a' :: FOLForm) (ok :: Bool) (res :: FOLForm) ->
    DerivesFOL th (FImp a b) ->
    DerivesFOL th a' ->
    eqFForm a a' :~: ok ->
    checkFOLMPArgs b ok :~: Just res ->
    DerivesFOL th res
checkFOLMPArgsSound _ _ _ False _ _ _ _ eq = case eq of {}
checkFOLMPArgsSound a _ a' True _ d1 d2 eqA Refl =
    case eqFFormSound a a' eqA of Refl -> DFMP (Is a) d1 d2

-- | Machine-checked soundness of the Hilbert FOL proof checker 'checkFOLProof'.
checkFOLProofSound ::
    foreach (th :: TheoryTag) (p :: FOLProof) (phi :: FOLForm) ->
    checkFOLProof th p :~: Just phi ->
    DerivesFOL th phi
checkFOLProofSound th (PAxTheory i) phi eq = DFAxTheory (Is i) (lookupFFormSound i (theoryAxiomList th) phi eq)
checkFOLProofSound th (PAxPAInd phi) _ eq = case th of
    ThPA -> case eq of Refl -> DFAxPAInd (Is phi)
    ThInconsistent -> case eq of {}
    ThZF -> case eq of {}
checkFOLProofSound th (PAxZFSep phi) _ eq = case th of
    ThZF -> case eq of Refl -> DFAxZFSep (Is phi)
    ThInconsistent -> case eq of {}
    ThPA -> case eq of {}
checkFOLProofSound th (PAxZFRep phi) _ eq = case th of
    ThZF -> case eq of Refl -> DFAxZFRep (Is phi)
    ThInconsistent -> case eq of {}
    ThPA -> case eq of {}
checkFOLProofSound _ (PAxK a b) _ Refl = DFAxK (Is a) (Is b)
checkFOLProofSound _ (PAxS a b c) _ Refl = DFAxS (Is a) (Is b) (Is c)
checkFOLProofSound _ (PAxDNE a) _ Refl = DFAxDNE (Is a)
checkFOLProofSound _ (PAxUI phi t) _ Refl = DFAxUI (Is phi) (Is t)
checkFOLProofSound _ (PAxAllImp a b) _ Refl = DFAxAllImp (Is a) (Is b)
checkFOLProofSound _ (PAxAllVac a) _ Refl = DFAxAllVac (Is a)
checkFOLProofSound _ PAxEqRefl _ Refl = DFAxEqRefl
checkFOLProofSound _ PAxEqSym _ Refl = DFAxEqSym
checkFOLProofSound _ PAxEqTrans _ Refl = DFAxEqTrans
checkFOLProofSound _ (PAxEqCong phi t u) _ Refl = DFAxEqCong (Is phi) (Is t) (Is u)
checkFOLProofSound th (PMP p1 p2) phi eq = case reveal (checkFOLProof th p1) of
    Reveal Nothing eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (Just FBot) eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (Just (FEq _ _)) eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (Just (FMem _ _)) eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (Just (FAll _)) eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (Just (FImp a b)) eq1 -> case eq1 of
        Refl -> case reveal (checkFOLProof th p2) of
            Reveal Nothing eq2 -> case eq2 of Refl -> case eq of {}
            Reveal (Just a') eq2 -> case eq2 of
                Refl ->
                    checkFOLMPArgsSound
                        a
                        b
                        a'
                        (eqFForm a a')
                        phi
                        (checkFOLProofSound th p1 (FImp a b) eq1)
                        (checkFOLProofSound th p2 a' eq2)
                        Refl
                        eq
checkFOLProofSound th (PGen p) _ eq = case reveal (checkFOLProof th p) of
    Reveal Nothing eq0 -> case eq0 of Refl -> case eq of {}
    Reveal (Just a) eq0 -> case eq0 of
        Refl -> case eq of Refl -> DFGen (checkFOLProofSound th p a eq0)

-- | Existential proof object accepted by 'checkFOLProof'.
type CheckedFOLProof :: TheoryTag -> FOLForm -> Type
data CheckedFOLProof th phi where
    MkCheckedFOLProof :: Is (p :: FOLProof) -> checkFOLProof th p :~: Just phi -> CheckedFOLProof th phi

-- | Completeness of 'checkFOLProof': every declarative 'DerivesFOL' derivation produces an accepted 'FOLProof'.
derivesFOLToProof ::
    forall (th :: TheoryTag) (phi :: FOLForm).
    DerivesFOL th phi ->
    CheckedFOLProof th phi
derivesFOLToProof (DFAxTheory (Is i) lf) = MkCheckedFOLProof (Is (PAxTheory i)) (lookupFFormComplete lf)
derivesFOLToProof (DFAxPAInd (Is phi)) = MkCheckedFOLProof (Is (PAxPAInd phi)) Refl
derivesFOLToProof (DFAxZFSep (Is phi)) = MkCheckedFOLProof (Is (PAxZFSep phi)) Refl
derivesFOLToProof (DFAxZFRep (Is phi)) = MkCheckedFOLProof (Is (PAxZFRep phi)) Refl
derivesFOLToProof (DFAxK (Is a) (Is b)) = MkCheckedFOLProof (Is (PAxK a b)) Refl
derivesFOLToProof (DFAxS (Is a) (Is b) (Is c)) = MkCheckedFOLProof (Is (PAxS a b c)) Refl
derivesFOLToProof (DFAxDNE (Is a)) = MkCheckedFOLProof (Is (PAxDNE a)) Refl
derivesFOLToProof (DFAxUI (Is phi) (Is t)) = MkCheckedFOLProof (Is (PAxUI phi t)) Refl
derivesFOLToProof (DFAxAllImp (Is a) (Is b)) = MkCheckedFOLProof (Is (PAxAllImp a b)) Refl
derivesFOLToProof (DFAxAllVac (Is a)) = MkCheckedFOLProof (Is (PAxAllVac a)) Refl
derivesFOLToProof DFAxEqRefl = MkCheckedFOLProof (Is PAxEqRefl) Refl
derivesFOLToProof DFAxEqSym = MkCheckedFOLProof (Is PAxEqSym) Refl
derivesFOLToProof DFAxEqTrans = MkCheckedFOLProof (Is PAxEqTrans) Refl
derivesFOLToProof (DFAxEqCong (Is phi) (Is t) (Is u)) = MkCheckedFOLProof (Is (PAxEqCong phi t u)) Refl
derivesFOLToProof (DFMP (Is a) d1 d2) = case derivesFOLToProof d1 of
    MkCheckedFOLProof (Is p1) eq1 -> case derivesFOLToProof d2 of
        MkCheckedFOLProof (Is p2) eq2 -> case eq1 of
            Refl -> case eq2 of
                Refl -> case eqFFormRefl a of
                    Refl -> MkCheckedFOLProof (Is (PMP p1 p2)) Refl
derivesFOLToProof (DFGen d) = case derivesFOLToProof d of
    MkCheckedFOLProof (Is p) eq -> case eq of
        Refl -> MkCheckedFOLProof (Is (PGen p)) Refl

--------------------------------------------------------------------------------
-- Part 3: Cantor left-inverses for FOLTerm, FOLForm, and FOLProof
--------------------------------------------------------------------------------

-- | Fuel-bounded decoding inverts 'encodeFOLTerm' whenever @Succ (encodeFOLTerm t) <= fuel@.
decodeFOLTermAtFuel ::
    foreach (t :: FOLTerm) (fuel :: Nat) ->
    LE (Succ (encodeFOLTerm t)) fuel ->
    decodeFOLTermAt fuel (encodeFOLTerm t) :~: t
decodeFOLTermAtFuel _ Zero le = case le of {}
decodeFOLTermAtFuel FTZero (Succ _) _ = Refl
decodeFOLTermAtFuel (FTVar x) (Succ _) _ = case unpairPair Zero x of Refl -> Refl
decodeFOLTermAtFuel (FTSucc t) (Succ k) (LESucc le) =
    let leT = leTrans (LESucc (lePairR (Succ Zero) (encodeFOLTerm t))) le
     in case unpairPair (Succ Zero) (encodeFOLTerm t) of
            Refl -> case decodeFOLTermAtFuel t k leT of Refl -> Refl
decodeFOLTermAtFuel (FTAdd t u) (Succ k) (LESucc le) =
    let p = pair (encodeFOLTerm t) (encodeFOLTerm u)
        leP = leTrans (LESucc (lePairR (Succ (Succ Zero)) p)) le
        leT = leTrans (LESucc (lePairL (encodeFOLTerm t) (encodeFOLTerm u))) leP
        leU = leTrans (LESucc (lePairR (encodeFOLTerm t) (encodeFOLTerm u))) leP
     in case unpairPair (Succ (Succ Zero)) p of
            Refl -> case unpairPair (encodeFOLTerm t) (encodeFOLTerm u) of
                Refl -> case decodeFOLTermAtFuel t k leT of
                    Refl -> case decodeFOLTermAtFuel u k leU of Refl -> Refl
decodeFOLTermAtFuel (FTMul t u) (Succ k) (LESucc le) =
    let p = pair (encodeFOLTerm t) (encodeFOLTerm u)
        leP = leTrans (LESucc (lePairR (Succ (Succ (Succ Zero))) p)) le
        leT = leTrans (LESucc (lePairL (encodeFOLTerm t) (encodeFOLTerm u))) leP
        leU = leTrans (LESucc (lePairR (encodeFOLTerm t) (encodeFOLTerm u))) leP
     in case unpairPair (Succ (Succ (Succ Zero))) p of
            Refl -> case unpairPair (encodeFOLTerm t) (encodeFOLTerm u) of
                Refl -> case decodeFOLTermAtFuel t k leT of
                    Refl -> case decodeFOLTermAtFuel u k leU of Refl -> Refl

-- | Exact left inverse of 'FOLTerm' Cantor coding.
decodeEncodeFOLTerm :: foreach (t :: FOLTerm) -> decodeFOLTerm (encodeFOLTerm t) :~: t
decodeEncodeFOLTerm t = decodeFOLTermAtFuel t (Succ (encodeFOLTerm t)) (leRefl (Succ (encodeFOLTerm t)))

-- | Fuel-bounded decoding inverts 'encodeFOLForm' whenever @Succ (encodeFOLForm f) <= fuel@.
decodeFOLFormAtFuel ::
    foreach (f :: FOLForm) (fuel :: Nat) ->
    LE (Succ (encodeFOLForm f)) fuel ->
    decodeFOLFormAt fuel (encodeFOLForm f) :~: f
decodeFOLFormAtFuel _ Zero le = case le of {}
decodeFOLFormAtFuel FBot (Succ _) _ = Refl
decodeFOLFormAtFuel (FEq t u) (Succ _) _ =
    case unpairPair Zero (pair (encodeFOLTerm t) (encodeFOLTerm u)) of
        Refl -> case unpairPair (encodeFOLTerm t) (encodeFOLTerm u) of
            Refl -> case decodeEncodeFOLTerm t of
                Refl -> case decodeEncodeFOLTerm u of Refl -> Refl
decodeFOLFormAtFuel (FMem t u) (Succ _) _ =
    case unpairPair (Succ Zero) (pair (encodeFOLTerm t) (encodeFOLTerm u)) of
        Refl -> case unpairPair (encodeFOLTerm t) (encodeFOLTerm u) of
            Refl -> case decodeEncodeFOLTerm t of
                Refl -> case decodeEncodeFOLTerm u of Refl -> Refl
decodeFOLFormAtFuel (FImp a b) (Succ k) (LESucc le) =
    let p = pair (encodeFOLForm a) (encodeFOLForm b)
        leP = leTrans (LESucc (lePairR (Succ (Succ Zero)) p)) le
        leA = leTrans (LESucc (lePairL (encodeFOLForm a) (encodeFOLForm b))) leP
        leB = leTrans (LESucc (lePairR (encodeFOLForm a) (encodeFOLForm b))) leP
     in case unpairPair (Succ (Succ Zero)) p of
            Refl -> case unpairPair (encodeFOLForm a) (encodeFOLForm b) of
                Refl -> case decodeFOLFormAtFuel a k leA of
                    Refl -> case decodeFOLFormAtFuel b k leB of Refl -> Refl
decodeFOLFormAtFuel (FAll a) (Succ k) (LESucc le) =
    let leA = leTrans (LESucc (lePairR (Succ (Succ (Succ Zero))) (encodeFOLForm a))) le
     in case unpairPair (Succ (Succ (Succ Zero))) (encodeFOLForm a) of
            Refl -> case decodeFOLFormAtFuel a k leA of Refl -> Refl

-- | Exact left inverse of 'FOLForm' Cantor coding.
decodeEncodeFOLForm :: foreach (f :: FOLForm) -> decodeFOLForm (encodeFOLForm f) :~: f
decodeEncodeFOLForm f = decodeFOLFormAtFuel f (Succ (encodeFOLForm f)) (leRefl (Succ (encodeFOLForm f)))

-- | Fuel-bounded decoding inverts 'encodeFOLProof' whenever @Succ (encodeFOLProof p) <= fuel@.
decodeFOLProofAtFuel ::
    foreach (p :: FOLProof) (fuel :: Nat) ->
    LE (Succ (encodeFOLProof p)) fuel ->
    decodeFOLProofAt fuel (encodeFOLProof p) :~: p
decodeFOLProofAtFuel _ Zero le = case le of {}
decodeFOLProofAtFuel (PAxTheory Zero) (Succ _) _ = Refl
decodeFOLProofAtFuel (PAxTheory (Succ Zero)) (Succ _) _ = Refl
decodeFOLProofAtFuel (PAxTheory (Succ (Succ i))) (Succ _) _ =
    case unpairPair (Succ (Succ Zero)) i of Refl -> Refl
decodeFOLProofAtFuel (PAxPAInd phi) (Succ _) _ =
    case unpairPair (Succ (Succ (Succ Zero))) (encodeFOLForm phi) of
        Refl -> case decodeEncodeFOLForm phi of Refl -> Refl
decodeFOLProofAtFuel (PAxZFSep phi) (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ Zero)))) (encodeFOLForm phi) of
        Refl -> case decodeEncodeFOLForm phi of Refl -> Refl
decodeFOLProofAtFuel (PAxZFRep phi) (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ Zero))))) (encodeFOLForm phi) of
        Refl -> case decodeEncodeFOLForm phi of Refl -> Refl
decodeFOLProofAtFuel (PAxK a b) (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (pair (encodeFOLForm a) (encodeFOLForm b)) of
        Refl -> case unpairPair (encodeFOLForm a) (encodeFOLForm b) of
            Refl -> case decodeEncodeFOLForm a of
                Refl -> case decodeEncodeFOLForm b of Refl -> Refl
decodeFOLProofAtFuel (PAxS a b c) (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (pair (encodeFOLForm a) (pair (encodeFOLForm b) (encodeFOLForm c))) of
        Refl -> case unpairPair (encodeFOLForm a) (pair (encodeFOLForm b) (encodeFOLForm c)) of
            Refl -> case unpairPair (encodeFOLForm b) (encodeFOLForm c) of
                Refl -> case decodeEncodeFOLForm a of
                    Refl -> case decodeEncodeFOLForm b of
                        Refl -> case decodeEncodeFOLForm c of Refl -> Refl
decodeFOLProofAtFuel (PAxDNE a) (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (encodeFOLForm a) of
        Refl -> case decodeEncodeFOLForm a of Refl -> Refl
decodeFOLProofAtFuel (PAxUI phi t) (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (pair (encodeFOLForm phi) (encodeFOLTerm t)) of
        Refl -> case unpairPair (encodeFOLForm phi) (encodeFOLTerm t) of
            Refl -> case decodeEncodeFOLForm phi of
                Refl -> case decodeEncodeFOLTerm t of Refl -> Refl
decodeFOLProofAtFuel (PAxAllImp a b) (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (pair (encodeFOLForm a) (encodeFOLForm b)) of
        Refl -> case unpairPair (encodeFOLForm a) (encodeFOLForm b) of
            Refl -> case decodeEncodeFOLForm a of
                Refl -> case decodeEncodeFOLForm b of Refl -> Refl
decodeFOLProofAtFuel (PAxAllVac a) (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) (encodeFOLForm a) of
        Refl -> case decodeEncodeFOLForm a of Refl -> Refl
decodeFOLProofAtFuel PAxEqRefl (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) Zero of Refl -> Refl
decodeFOLProofAtFuel PAxEqSym (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) Zero of Refl -> Refl
decodeFOLProofAtFuel PAxEqTrans (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) Zero of Refl -> Refl
decodeFOLProofAtFuel (PAxEqCong phi t u) (Succ _) _ =
    case unpairPair (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) (pair (encodeFOLForm phi) (pair (encodeFOLTerm t) (encodeFOLTerm u))) of
        Refl -> case unpairPair (encodeFOLForm phi) (pair (encodeFOLTerm t) (encodeFOLTerm u)) of
            Refl -> case unpairPair (encodeFOLTerm t) (encodeFOLTerm u) of
                Refl -> case decodeEncodeFOLForm phi of
                    Refl -> case decodeEncodeFOLTerm t of
                        Refl -> case decodeEncodeFOLTerm u of Refl -> Refl
decodeFOLProofAtFuel (PMP p1 p2) (Succ k) (LESucc le0) =
    let pr = pair (encodeFOLProof p1) (encodeFOLProof p2)
        leOuter = leTrans (leSuccR (leRefl (Succ (pair Zero pr)))) le0
        lePr = leTrans (LESucc (lePairR Zero pr)) leOuter
        leA = leTrans (LESucc (lePairL (encodeFOLProof p1) (encodeFOLProof p2))) lePr
        leB = leTrans (LESucc (lePairR (encodeFOLProof p1) (encodeFOLProof p2))) lePr
     in case unpairPair Zero pr of
            Refl -> case unpairPair (encodeFOLProof p1) (encodeFOLProof p2) of
                Refl -> case decodeFOLProofAtFuel p1 k leA of
                    Refl -> case decodeFOLProofAtFuel p2 k leB of Refl -> Refl
decodeFOLProofAtFuel (PGen p) (Succ k) (LESucc le0) =
    let leOuter = leTrans (leSuccR (leRefl (Succ (pair (Succ Zero) (encodeFOLProof p))))) le0
        leP = leTrans (LESucc (lePairR (Succ Zero) (encodeFOLProof p))) leOuter
     in case unpairPair (Succ Zero) (encodeFOLProof p) of
            Refl -> case decodeFOLProofAtFuel p k leP of Refl -> Refl

-- | Exact left inverse of 'FOLProof' Cantor coding.
decodeEncodeFOLProof :: foreach (p :: FOLProof) -> decodeFOLProof (encodeFOLProof p) :~: p
decodeEncodeFOLProof p = decodeFOLProofAtFuel p (Succ (encodeFOLProof p)) (leRefl (Succ (encodeFOLProof p)))

--------------------------------------------------------------------------------
-- Part 4: Two-way contradiction enumeration equivalence (halting <=> inconsistent)
--------------------------------------------------------------------------------

isJustFBotSound :: foreach (mf :: Maybe FOLForm) -> isJustFBot mf :~: True -> mf :~: Just FBot
isJustFBotSound (Just FBot) _ = Refl
isJustFBotSound (Just (FEq _ _)) eq = case eq of {}
isJustFBotSound (Just (FMem _ _)) eq = case eq of {}
isJustFBotSound (Just (FImp _ _)) eq = case eq of {}
isJustFBotSound (Just (FAll _)) eq = case eq of {}
isJustFBotSound Nothing eq = case eq of {}

-- | Soundness of contradiction enumeration: if step @n@ halts, theory @th@ proves @Bot@.
haltsAtSound ::
    foreach (th :: TheoryTag) (n :: Nat) ->
    haltsAt th n :~: True ->
    DerivesFOL th FBot
haltsAtSound th n eq =
    checkFOLProofSound th (decodeFOLProof n) FBot (isJustFBotSound (checkFOLProof th (decodeFOLProof n)) eq)

-- | Existential witness that the contradiction enumerator halts at some finite Cantor index @n@.
type SomeHaltingIndex :: TheoryTag -> Type
data SomeHaltingIndex th where
    MkSomeHaltingIndex :: Is (n :: Nat) -> haltsAt th n :~: True -> SomeHaltingIndex th

-- | Completeness of contradiction enumeration: every proof of @Bot@ in @th@ halts at a finite Cantor index.
haltsAtComplete ::
    foreach (th :: TheoryTag) ->
    DerivesFOL th FBot ->
    SomeHaltingIndex th
haltsAtComplete _ deriv = case derivesFOLToProof deriv of
    MkCheckedFOLProof (Is p) eqCheck ->
        case decodeEncodeFOLProof p of
            Refl -> case eqCheck of
                Refl -> MkSomeHaltingIndex (Is (encodeFOLProof p)) Refl

--------------------------------------------------------------------------------
-- Part 5: Compile-time halting witness on ThInconsistent
--------------------------------------------------------------------------------

-- | The inconsistent 2-axiom theory @{0 = 0, (0 = 0) -> Bot}@ halts at Cantor index @5@.
inconsistentHaltsAt5 :: haltsAt ThInconsistent (Succ (Succ (Succ (Succ (Succ Zero))))) :~: True
inconsistentHaltsAt5 = Refl

-- | Machine-checked contradiction derived directly from 'inconsistentHaltsAt5' via 'haltsAtSound'.
inconsistentDerivesBot :: DerivesFOL ThInconsistent FBot
inconsistentDerivesBot = haltsAtSound ThInconsistent (Succ (Succ (Succ (Succ (Succ Zero))))) inconsistentHaltsAt5
