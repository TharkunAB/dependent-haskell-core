{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax, linear-time flat-step verifier, and prefix-free
bit codec for compact Hilbert / MM0-style proof certificates across the
4-corner substructural lattice (@BCI@, @BCK@, @BCIW@, @SK@).

Kept in a dedicated plain-ADT module so every checker step and prefix codec
exports compiled source tables before "DHCore.Dep.Hilbert.Cert" proves
soundness ('checkHilbertCertSound') and bit-level invertibility
('certBitsRoundTrip').
-}
module DHCore.Dep.Hilbert.CertSyntax (
    -- * Flat-step Hilbert / MM0-style proof certificates
    HilbertStep (..),
    HilbertCert,
    lookupForm (..),
    checkMPArgs (..),
    checkMP (..),
    checkCDArgs (..),
    checkCD (..),
    checkSubstArg (..),
    checkStepK (..),
    checkStepW (..),
    checkStepS (..),
    checkStep (..),
    headForm (..),
    checkHilbertNext (..),
    checkHilbertSteps (..),
    checkHilbertCert (..),

    -- * Prefix-free bit encoding and exact bit-length measures
    natBitLen (..),
    encodeNatAcc (..),
    formBitLen (..),
    encodeFormAcc (..),
    fsubstBitLen (..),
    encodeFSubstAcc (..),
    stepBitLen (..),
    encodeStepAcc (..),
    certBitLen (..),
    encodeCertAcc (..),
    encodeCertBits (..),

    -- * Fuel-bounded prefix decoders
    StepTagF2 (..),
    StepTagF3 (..),
    StepTagN2 (..),
    mkStepF2 (..),
    mkStepF3 (..),
    mkStepN2 (..),
    decodeNatSucc (..),
    decodeNatAt (..),
    decodeFormAtom (..),
    decodeFormArr2 (..),
    decodeFormArr1 (..),
    decodeFormAt (..),
    decodeFSubst3 (..),
    decodeFSubst2 (..),
    decodeFSubst1 (..),
    decodeFSubstAt (..),
    decodeStepF1 (..),
    decodeStepF2B (..),
    decodeStepF2 (..),
    decodeStepF3C (..),
    decodeStepF3B (..),
    decodeStepF3 (..),
    decodeStepN2B (..),
    decodeStepN2 (..),
    decodeStepSubst2 (..),
    decodeStepSubst1 (..),
    decodeStepAt (..),
    decodeCertCons2 (..),
    decodeCertCons1 (..),
    decodeCertAt (..),
    decodeCertFinish (..),
    decodeCertBits (..),
) where

import DHCore.Dep.Hilbert.BetaSyntax (Bit (..), lenBits (..))
import DHCore.Dep.Hilbert.Syntax (
    FSubst (..),
    Form (..),
    Tier (..),
    applyFSubst (..),
    condensedDetach (..),
    eqForm (..),
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Flat-step DAG Hilbert / MM0-style proof certificates]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Metamath Zero (Carneiro, "Metamath Zero: Designing a Theorem Prover
Prover", CICM 2020, arXiv:1910.10703) and Hindley & Meredith (1990, JSL
55(1):90-105), a 'HilbertCert' is a flat sequence of proof steps checked
left-to-right against a reverse-indexed tape of already-verified formulas
(index @0@ is the most recently proved formula, index @k@ is @k@ steps back):

  * Axiom instantiations ('HSB', 'HSC', 'HSI', 'HSK', 'HSW', 'HSS') gated by
    the requested substructural 'Tier' ('TierBCI', 'TierBCK', 'TierBCIW',
    'TierSK').
  * Uniform substitution ('HSSubst i s') instantiating any earlier lemma on
    the tape with a simultaneous formula substitution.
  * Modus Ponens ('HSMP i j') detaching @b@ from @a -> b@ at @i@ and @a@ at @j@.
  * Condensed Detachment ('HSCD i j', Rule D) computing the principal MGU
    consequence of earlier formulas @i@ and @j@ without repeating intermediate
    formula instantiations.

Because earlier lemmas are referenced by De Bruijn tape offset, DAG proofs
stay linear in size even when their corresponding Hilbert combinator tree
would grow exponentially. Every step is verified by the ~60-line total
checker 'checkHilbertCert', whose soundness theorem ('checkHilbertCertSound'
in "DHCore.Dep.Hilbert.Cert") constructs a closed 'Hilbert' derivation in the
requested tier.
-}

-- | One step in a flat DAG Hilbert / MM0-style proof certificate.
data HilbertStep
    = HSB Form Form Form
    | HSC Form Form Form
    | HSI Form
    | HSK Form Form
    | HSW Form Form
    | HSS Form Form Form
    | HSSubst Nat FSubst
    | HSMP Nat Nat
    | HSCD Nat Nat
    deriving (Eq, Show)

-- | A flat sequence of proof steps; the final step's formula is the theorem proved.
type HilbertCert = List HilbertStep

-- | Look up a previously verified formula by reverse tape offset (@0@ = most recent).
lookupForm :: Nat -> List Form -> Maybe Form
lookupForm _ [] = Nothing
lookupForm Zero (f : _) = Just f
lookupForm (Succ i) (_ : fs) = lookupForm i fs

-- | Check Modus Ponens on resolved major and minor formulas.
checkMPArgs :: Form -> Form -> Bool -> Maybe Form
checkMPArgs _ b True = Just b
checkMPArgs _ _ False = Nothing

-- | Modus Ponens step helper: requires @Just (FArr a b)@ and @Just a'@ with @eqForm a a' == True@.
checkMP :: Maybe Form -> Maybe Form -> Maybe Form
checkMP Nothing _ = Nothing
checkMP (Just (FAtom _)) _ = Nothing
checkMP (Just (FArr _ _)) Nothing = Nothing
checkMP (Just (FArr a b)) (Just a') = checkMPArgs a b (eqForm a a')

-- | Condensed Detachment step helper: applies 'condensedDetach' to resolved major and minor formulas.
checkCDArgs :: Form -> Form -> Maybe Form
checkCDArgs maj minF = condensedDetach maj minF

-- | Resolve both premises for Condensed Detachment ('HSCD').
checkCD :: Maybe Form -> Maybe Form -> Maybe Form
checkCD Nothing _ = Nothing
checkCD (Just _) Nothing = Nothing
checkCD (Just maj) (Just minF) = checkCDArgs maj minF

-- | Apply a substitution to a resolved tape formula.
checkSubstArg :: FSubst -> Maybe Form -> Maybe Form
checkSubstArg _ Nothing = Nothing
checkSubstArg s (Just f) = Just (applyFSubst s f)

-- | Gate axiom @K@ by resource tier (@BCK@ and @SK@ only).
checkStepK :: Tier -> Form -> Form -> Maybe Form
checkStepK TierBCI _ _ = Nothing
checkStepK TierBCK a b = Just (FArr a (FArr b a))
checkStepK TierBCIW _ _ = Nothing
checkStepK TierSK a b = Just (FArr a (FArr b a))

-- | Gate axiom @W@ by resource tier (@BCIW@ and @SK@ only).
checkStepW :: Tier -> Form -> Form -> Maybe Form
checkStepW TierBCI _ _ = Nothing
checkStepW TierBCK _ _ = Nothing
checkStepW TierBCIW a b = Just (FArr (FArr a (FArr a b)) (FArr a b))
checkStepW TierSK a b = Just (FArr (FArr a (FArr a b)) (FArr a b))

-- | Gate axiom @S@ by resource tier (@SK@ only).
checkStepS :: Tier -> Form -> Form -> Form -> Maybe Form
checkStepS TierBCI _ _ _ = Nothing
checkStepS TierBCK _ _ _ = Nothing
checkStepS TierBCIW _ _ _ = Nothing
checkStepS TierSK a b c = Just (FArr (FArr a (FArr b c)) (FArr (FArr a b) (FArr a c)))

-- | Verify a single 'HilbertStep' against the current 'Tier' and proved tape.
checkStep :: Tier -> List Form -> HilbertStep -> Maybe Form
checkStep _ _ (HSB a b c) = Just (FArr (FArr b c) (FArr (FArr a b) (FArr a c)))
checkStep _ _ (HSC a b c) = Just (FArr (FArr a (FArr b c)) (FArr b (FArr a c)))
checkStep _ _ (HSI a) = Just (FArr a a)
checkStep tier _ (HSK a b) = checkStepK tier a b
checkStep tier _ (HSW a b) = checkStepW tier a b
checkStep tier _ (HSS a b c) = checkStepS tier a b c
checkStep _ tape (HSSubst i s) = checkSubstArg s (lookupForm i tape)
checkStep _ tape (HSMP i j) = checkMP (lookupForm i tape) (lookupForm j tape)
checkStep _ tape (HSCD i j) = checkCD (lookupForm i tape) (lookupForm j tape)

-- | Return the most recently proved formula on the tape.
headForm :: List Form -> Maybe Form
headForm [] = Nothing
headForm (f : _) = Just f

-- | Continue checking remaining steps after pushing one verified formula onto the tape.
checkHilbertNext :: Tier -> List Form -> HilbertCert -> Maybe Form -> Maybe Form
checkHilbertNext _ _ _ Nothing = Nothing
checkHilbertNext tier tape rest (Just f) = checkHilbertSteps tier (f : tape) rest

-- | Verify a list of proof steps left-to-right, returning the final proved formula.
checkHilbertSteps :: Tier -> List Form -> HilbertCert -> Maybe Form
checkHilbertSteps _ tape [] = headForm tape
checkHilbertSteps tier tape (st : rest) = checkHilbertNext tier tape rest (checkStep tier tape st)

-- | Linear-time total verifier for a closed 'HilbertCert' in the requested 'Tier'.
checkHilbertCert :: Tier -> HilbertCert -> Maybe Form
checkHilbertCert tier cert = checkHilbertSteps tier [] cert

--------------------------------------------------------------------------------
-- Prefix-free bit encoding and exact bit-length measures
--------------------------------------------------------------------------------

-- | Exact bit length of unary prefix coding of 'Nat' (@1^n 0@).
natBitLen :: Nat -> Nat
natBitLen Zero = Succ Zero
natBitLen (Succ n) = Succ (natBitLen n)

-- | Append unary prefix code @1^n 0@ onto an accumulator bit list.
encodeNatAcc :: Nat -> List Bit -> List Bit
encodeNatAcc Zero acc = B0 : acc
encodeNatAcc (Succ n) acc = B1 : encodeNatAcc n acc

-- | Exact bit length of prefix-coded 'Form'.
formBitLen :: Form -> Nat
formBitLen (FAtom n) = Succ (natBitLen n)
formBitLen (FArr a b) = Succ (plus (formBitLen a) (formBitLen b))

-- | Append prefix-coded 'Form' (@0 ++ nat@ for 'FAtom', @1 ++ a ++ b@ for 'FArr').
encodeFormAcc :: Form -> List Bit -> List Bit
encodeFormAcc (FAtom n) acc = B0 : encodeNatAcc n acc
encodeFormAcc (FArr a b) acc = B1 : encodeFormAcc a (encodeFormAcc b acc)

-- | Exact bit length of prefix-coded 'FSubst'.
fsubstBitLen :: FSubst -> Nat
fsubstBitLen FSNil = Succ Zero
fsubstBitLen (FSCons x f rest) = Succ (plus (natBitLen x) (plus (formBitLen f) (fsubstBitLen rest)))

-- | Append prefix-coded 'FSubst' (@0@ for nil, @1 ++ x ++ f ++ rest@ for cons).
encodeFSubstAcc :: FSubst -> List Bit -> List Bit
encodeFSubstAcc FSNil acc = B0 : acc
encodeFSubstAcc (FSCons x f rest) acc = B1 : encodeNatAcc x (encodeFormAcc f (encodeFSubstAcc rest acc))

-- | Exact bit length of one prefix-coded 'HilbertStep' (4-bit opcode + payload).
stepBitLen :: HilbertStep -> Nat
stepBitLen (HSB a b c) = Succ (Succ (Succ (Succ (plus (formBitLen a) (plus (formBitLen b) (formBitLen c))))))
stepBitLen (HSC a b c) = Succ (Succ (Succ (Succ (plus (formBitLen a) (plus (formBitLen b) (formBitLen c))))))
stepBitLen (HSI a) = Succ (Succ (Succ (Succ (formBitLen a))))
stepBitLen (HSK a b) = Succ (Succ (Succ (Succ (plus (formBitLen a) (formBitLen b)))))
stepBitLen (HSW a b) = Succ (Succ (Succ (Succ (plus (formBitLen a) (formBitLen b)))))
stepBitLen (HSS a b c) = Succ (Succ (Succ (Succ (plus (formBitLen a) (plus (formBitLen b) (formBitLen c))))))
stepBitLen (HSSubst i s) = Succ (Succ (Succ (Succ (plus (natBitLen i) (fsubstBitLen s)))))
stepBitLen (HSMP i j) = Succ (Succ (Succ (Succ (plus (natBitLen i) (natBitLen j)))))
stepBitLen (HSCD i j) = Succ (Succ (Succ (Succ (plus (natBitLen i) (natBitLen j)))))

-- | Append prefix-coded 'HilbertStep' with 4-bit opcode tags (@0000@ .. @1000@).
encodeStepAcc :: HilbertStep -> List Bit -> List Bit
encodeStepAcc (HSB a b c) acc = B0 : B0 : B0 : B0 : encodeFormAcc a (encodeFormAcc b (encodeFormAcc c acc))
encodeStepAcc (HSC a b c) acc = B0 : B0 : B0 : B1 : encodeFormAcc a (encodeFormAcc b (encodeFormAcc c acc))
encodeStepAcc (HSI a) acc = B0 : B0 : B1 : B0 : encodeFormAcc a acc
encodeStepAcc (HSK a b) acc = B0 : B0 : B1 : B1 : encodeFormAcc a (encodeFormAcc b acc)
encodeStepAcc (HSW a b) acc = B0 : B1 : B0 : B0 : encodeFormAcc a (encodeFormAcc b acc)
encodeStepAcc (HSS a b c) acc = B0 : B1 : B0 : B1 : encodeFormAcc a (encodeFormAcc b (encodeFormAcc c acc))
encodeStepAcc (HSSubst i s) acc = B0 : B1 : B1 : B0 : encodeNatAcc i (encodeFSubstAcc s acc)
encodeStepAcc (HSMP i j) acc = B0 : B1 : B1 : B1 : encodeNatAcc i (encodeNatAcc j acc)
encodeStepAcc (HSCD i j) acc = B1 : B0 : B0 : B0 : encodeNatAcc i (encodeNatAcc j acc)

-- | Exact bit length of a prefix-coded 'HilbertCert'.
certBitLen :: HilbertCert -> Nat
certBitLen [] = Succ Zero
certBitLen (st : rest) = Succ (plus (stepBitLen st) (certBitLen rest))

-- | Append prefix-coded 'HilbertCert' (@0@ for empty, @1 ++ step ++ rest@ for cons).
encodeCertAcc :: HilbertCert -> List Bit -> List Bit
encodeCertAcc [] acc = B0 : acc
encodeCertAcc (st : rest) acc = B1 : encodeStepAcc st (encodeCertAcc rest acc)

-- | Encode a 'HilbertCert' to its prefix-free bit stream.
encodeCertBits :: HilbertCert -> List Bit
encodeCertBits cert = encodeCertAcc cert []

--------------------------------------------------------------------------------
-- Fuel-bounded prefix decoders (strictly structural on fuel, zero mutual rec)
--------------------------------------------------------------------------------

-- | Increment a decoded 'Nat'.
decodeNatSucc :: Maybe (Tuple2 Nat (List Bit)) -> Maybe (Tuple2 Nat (List Bit))
decodeNatSucc Nothing = Nothing
decodeNatSucc (Just (n, rest)) = Just (Succ n, rest)

-- | Fuel-bounded prefix decoder for unary 'Nat'.
decodeNatAt :: Nat -> List Bit -> Maybe (Tuple2 Nat (List Bit))
decodeNatAt Zero _ = Nothing
decodeNatAt (Succ _) [] = Nothing
decodeNatAt (Succ _) (B0 : bs) = Just (Zero, bs)
decodeNatAt (Succ k) (B1 : bs) = decodeNatSucc (decodeNatAt k bs)

-- | Wrap a decoded 'Nat' as 'FAtom'.
decodeFormAtom :: Maybe (Tuple2 Nat (List Bit)) -> Maybe (Tuple2 Form (List Bit))
decodeFormAtom Nothing = Nothing
decodeFormAtom (Just (n, rest)) = Just (FAtom n, rest)

-- | Combine decoded domain and codomain into 'FArr'.
decodeFormArr2 :: Form -> Maybe (Tuple2 Form (List Bit)) -> Maybe (Tuple2 Form (List Bit))
decodeFormArr2 _ Nothing = Nothing
decodeFormArr2 a (Just (b, rest)) = Just (FArr a b, rest)

-- | Continue decoding an implication after its domain formula.
decodeFormArr1 :: Nat -> Maybe (Tuple2 Form (List Bit)) -> Maybe (Tuple2 Form (List Bit))
decodeFormArr1 _ Nothing = Nothing
decodeFormArr1 k (Just (a, rest)) = decodeFormArr2 a (decodeFormAt k rest)

-- | Fuel-bounded prefix decoder for 'Form'.
decodeFormAt :: Nat -> List Bit -> Maybe (Tuple2 Form (List Bit))
decodeFormAt Zero _ = Nothing
decodeFormAt (Succ _) [] = Nothing
decodeFormAt (Succ k) (B0 : bs) = decodeFormAtom (decodeNatAt k bs)
decodeFormAt (Succ k) (B1 : bs) = decodeFormArr1 k (decodeFormAt k bs)

-- | Combine decoded substitution binding and tail into 'FSCons'.
decodeFSubst3 :: Nat -> Form -> Maybe (Tuple2 FSubst (List Bit)) -> Maybe (Tuple2 FSubst (List Bit))
decodeFSubst3 _ _ Nothing = Nothing
decodeFSubst3 x f (Just (s, rest)) = Just (FSCons x f s, rest)

-- | Continue decoding an 'FSubst' tail after decoding the target formula.
decodeFSubst2 :: Nat -> Nat -> Maybe (Tuple2 Form (List Bit)) -> Maybe (Tuple2 FSubst (List Bit))
decodeFSubst2 _ _ Nothing = Nothing
decodeFSubst2 k x (Just (f, rest)) = decodeFSubst3 x f (decodeFSubstAt k rest)

-- | Continue decoding an 'FSubst' entry after decoding its atom index.
decodeFSubst1 :: Nat -> Maybe (Tuple2 Nat (List Bit)) -> Maybe (Tuple2 FSubst (List Bit))
decodeFSubst1 _ Nothing = Nothing
decodeFSubst1 k (Just (x, rest)) = decodeFSubst2 k x (decodeFormAt k rest)

-- | Fuel-bounded prefix decoder for 'FSubst'.
decodeFSubstAt :: Nat -> List Bit -> Maybe (Tuple2 FSubst (List Bit))
decodeFSubstAt Zero _ = Nothing
decodeFSubstAt (Succ _) [] = Nothing
decodeFSubstAt (Succ _) (B0 : bs) = Just (FSNil, bs)
decodeFSubstAt (Succ k) (B1 : bs) = decodeFSubst1 k (decodeNatAt k bs)

-- | First-order tag for 2-formula certificate steps ('HSK', 'HSW').
data StepTagF2 = TagHSK | TagHSW
    deriving (Eq, Show)

-- | First-order tag for 3-formula certificate steps ('HSB', 'HSC', 'HSS').
data StepTagF3 = TagHSB | TagHSC | TagHSS
    deriving (Eq, Show)

-- | First-order tag for 2-index certificate steps ('HSMP', 'HSCD').
data StepTagN2 = TagHSMP | TagHSCD
    deriving (Eq, Show)

-- | Construct a 2-formula step from its tag.
mkStepF2 :: StepTagF2 -> Form -> Form -> HilbertStep
mkStepF2 TagHSK a b = HSK a b
mkStepF2 TagHSW a b = HSW a b

-- | Construct a 3-formula step from its tag.
mkStepF3 :: StepTagF3 -> Form -> Form -> Form -> HilbertStep
mkStepF3 TagHSB a b c = HSB a b c
mkStepF3 TagHSC a b c = HSC a b c
mkStepF3 TagHSS a b c = HSS a b c

-- | Construct a 2-index step from its tag.
mkStepN2 :: StepTagN2 -> Nat -> Nat -> HilbertStep
mkStepN2 TagHSMP i j = HSMP i j
mkStepN2 TagHSCD i j = HSCD i j

-- | Wrap a 1-formula step constructor ('HSI').
decodeStepF1 :: Maybe (Tuple2 Form (List Bit)) -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepF1 Nothing = Nothing
decodeStepF1 (Just (a, rest)) = Just (HSI a, rest)

-- | Finish a 2-formula step constructor ('HSK', 'HSW').
decodeStepF2B :: StepTagF2 -> Form -> Maybe (Tuple2 Form (List Bit)) -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepF2B _ _ Nothing = Nothing
decodeStepF2B tag a (Just (b, rest)) = Just (mkStepF2 tag a b, rest)

-- | Decode a 2-formula step payload.
decodeStepF2 :: StepTagF2 -> Nat -> Maybe (Tuple2 Form (List Bit)) -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepF2 _ _ Nothing = Nothing
decodeStepF2 tag k (Just (a, rest)) = decodeStepF2B tag a (decodeFormAt k rest)

-- | Finish a 3-formula step constructor ('HSB', 'HSC', 'HSS').
decodeStepF3C :: StepTagF3 -> Form -> Form -> Maybe (Tuple2 Form (List Bit)) -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepF3C _ _ _ Nothing = Nothing
decodeStepF3C tag a b (Just (c, rest)) = Just (mkStepF3 tag a b c, rest)

-- | Continue a 3-formula step after the second formula.
decodeStepF3B :: StepTagF3 -> Nat -> Form -> Maybe (Tuple2 Form (List Bit)) -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepF3B _ _ _ Nothing = Nothing
decodeStepF3B tag k a (Just (b, rest)) = decodeStepF3C tag a b (decodeFormAt k rest)

-- | Decode a 3-formula step payload.
decodeStepF3 :: StepTagF3 -> Nat -> Maybe (Tuple2 Form (List Bit)) -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepF3 _ _ Nothing = Nothing
decodeStepF3 tag k (Just (a, rest)) = decodeStepF3B tag k a (decodeFormAt k rest)

-- | Finish a 2-index step constructor ('HSMP', 'HSCD').
decodeStepN2B :: StepTagN2 -> Nat -> Maybe (Tuple2 Nat (List Bit)) -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepN2B _ _ Nothing = Nothing
decodeStepN2B tag i (Just (j, rest)) = Just (mkStepN2 tag i j, rest)

-- | Decode a 2-index step payload.
decodeStepN2 :: StepTagN2 -> Nat -> Maybe (Tuple2 Nat (List Bit)) -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepN2 _ _ Nothing = Nothing
decodeStepN2 tag k (Just (i, rest)) = decodeStepN2B tag i (decodeNatAt k rest)

-- | Finish an 'HSSubst' step payload.
decodeStepSubst2 :: Nat -> Maybe (Tuple2 FSubst (List Bit)) -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepSubst2 _ Nothing = Nothing
decodeStepSubst2 i (Just (s, rest)) = Just (HSSubst i s, rest)

-- | Decode an 'HSSubst' step payload after its tape offset.
decodeStepSubst1 :: Nat -> Maybe (Tuple2 Nat (List Bit)) -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepSubst1 _ Nothing = Nothing
decodeStepSubst1 k (Just (i, rest)) = decodeStepSubst2 i (decodeFSubstAt k rest)

-- | Decode one prefix-coded 'HilbertStep' using fuel @k@.
decodeStepAt :: Nat -> List Bit -> Maybe (Tuple2 HilbertStep (List Bit))
decodeStepAt k (B0 : B0 : B0 : B0 : bs) = decodeStepF3 TagHSB k (decodeFormAt k bs)
decodeStepAt k (B0 : B0 : B0 : B1 : bs) = decodeStepF3 TagHSC k (decodeFormAt k bs)
decodeStepAt k (B0 : B0 : B1 : B0 : bs) = decodeStepF1 (decodeFormAt k bs)
decodeStepAt k (B0 : B0 : B1 : B1 : bs) = decodeStepF2 TagHSK k (decodeFormAt k bs)
decodeStepAt k (B0 : B1 : B0 : B0 : bs) = decodeStepF2 TagHSW k (decodeFormAt k bs)
decodeStepAt k (B0 : B1 : B0 : B1 : bs) = decodeStepF3 TagHSS k (decodeFormAt k bs)
decodeStepAt k (B0 : B1 : B1 : B0 : bs) = decodeStepSubst1 k (decodeNatAt k bs)
decodeStepAt k (B0 : B1 : B1 : B1 : bs) = decodeStepN2 TagHSMP k (decodeNatAt k bs)
decodeStepAt k (B1 : B0 : B0 : B0 : bs) = decodeStepN2 TagHSCD k (decodeNatAt k bs)
decodeStepAt _ (B1 : B0 : B0 : B1 : _) = Nothing
decodeStepAt _ (B1 : B0 : B1 : _ : _) = Nothing
decodeStepAt _ (B1 : B1 : _ : _ : _) = Nothing
decodeStepAt _ [] = Nothing
decodeStepAt _ (_ : []) = Nothing
decodeStepAt _ (_ : _ : []) = Nothing
decodeStepAt _ (_ : _ : _ : []) = Nothing

-- | Combine a decoded step and certificate tail.
decodeCertCons2 :: HilbertStep -> Maybe (Tuple2 HilbertCert (List Bit)) -> Maybe (Tuple2 HilbertCert (List Bit))
decodeCertCons2 _ Nothing = Nothing
decodeCertCons2 st (Just (restCert, restBits)) = Just (st : restCert, restBits)

-- | Continue decoding a certificate tail after decoding one step.
decodeCertCons1 :: Nat -> Maybe (Tuple2 HilbertStep (List Bit)) -> Maybe (Tuple2 HilbertCert (List Bit))
decodeCertCons1 _ Nothing = Nothing
decodeCertCons1 k (Just (st, restBits)) = decodeCertCons2 st (decodeCertAt k restBits)

-- | Fuel-bounded prefix decoder for 'HilbertCert'.
decodeCertAt :: Nat -> List Bit -> Maybe (Tuple2 HilbertCert (List Bit))
decodeCertAt Zero _ = Nothing
decodeCertAt (Succ _) [] = Nothing
decodeCertAt (Succ _) (B0 : bs) = Just ([], bs)
decodeCertAt (Succ k) (B1 : bs) = decodeCertCons1 k (decodeStepAt k bs)

-- | Accept a decoded 'HilbertCert' only when no trailing bits remain.
decodeCertFinish :: Maybe (Tuple2 HilbertCert (List Bit)) -> Maybe HilbertCert
decodeCertFinish Nothing = Nothing
decodeCertFinish (Just (c, [])) = Just c
decodeCertFinish (Just (_, _ : _)) = Nothing

-- | Decode a complete bit stream into a 'HilbertCert'.
decodeCertBits :: List Bit -> Maybe HilbertCert
decodeCertBits bs = decodeCertFinish (decodeCertAt (lenBits bs) bs)
