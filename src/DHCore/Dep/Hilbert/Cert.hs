{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Machine-checked soundness and prefix bit-codec invertibility for compact
flat-step Hilbert / MM0-style proof certificates ("DHCore.Dep.Hilbert.CertSyntax"):

  * Soundness of the linear-time flat-step verifier ('checkHilbertCertSound'):
    whenever @checkHilbertCert tier cert == Just f@, we constructively produce
    a closed 'Hilbert' derivation @SomeClosedHilbert tier f@ (complete with its
    extracted combinator proof term @e :: HTerm@) across all four substructural
    tiers (@BCI@, @BCK@, @BCIW@, @SK@).
  * Exact bit-length measures ('natBitLenExact', 'formBitLenExact',
    'fsubstBitLenExact', 'stepBitLenExact', 'certBitLenExact') and lossless
    prefix-free round-trip ('certBitsRoundTrip').
  * Example compact Condensed Detachment certificates ('certIdentitySK',
    'certComposeBCI', 'certSelfBootstrapDemo') verified inside the kernel.

See Note [Verified flat-step proof certificates and DAG sharing].
-}
module DHCore.Dep.Hilbert.Cert (
    -- * Existential closed Hilbert witness and verified proof tape
    SomeClosedHilbert (..),
    ProvedTape (..),
    lookupTapeSound,
    checkMPArgsSound,
    checkMPSound,
    checkCDArgsSound,
    checkCDSound,
    checkSubstArgSound,
    checkStepSound,
    checkHilbertNextSound,
    checkHilbertStepsSound,
    checkHilbertCertSound,

    -- * Exact prefix bit-length and lossless codec round-trip
    lenEncodeNatAcc,
    lenEncodeFormAcc,
    lenEncodeFSubstAcc,
    lenEncodeStepAcc,
    lenEncodeCertAcc,
    certBitLenExact,
    decodeNatAtFuel,
    decodeFormAtFuel,
    decodeFSubstAtFuel,
    decodeStepAtFuel,
    decodeCertAtFuel,
    certBitsRoundTrip,

    -- * Canonical compact Hilbert certificates
    certIdentityBCI,
    certIdentitySK,
    certComposeBB_BCI,
) where

import DHCore.Arith (LE (..), leSuccR, leTrans)
import DHCore.Dep.EraseThm.CallByNeed (plusAssoc, plusZeroR)
import DHCore.Dep.Hilbert.BetaSyntax (Bit (..), lenBits (..))
import DHCore.Dep.Hilbert.Bracket (
    AllEmpty (..),
    Hilbert (..),
    HilbertBCI (..),
    HilbertBCIW (..),
    HilbertBCK (..),
    HilbertSK (..),
    LinShape (..),
    hBSK,
    hCSK,
    hIBCK,
    hISK,
    hWSK,
    substHilbert,
 )
import DHCore.Dep.Hilbert.CertSyntax (
    HilbertCert,
    HilbertStep (..),
    StepTagF2 (..),
    StepTagF3 (..),
    StepTagN2 (..),
    certBitLen (..),
    checkCD (..),
    checkCDArgs (..),
    checkHilbertCert (..),
    checkHilbertNext (..),
    checkHilbertSteps (..),
    checkMP (..),
    checkMPArgs (..),
    checkStep (..),
    checkStepK (..),
    checkStepS (..),
    checkStepW (..),
    checkSubstArg (..),
    decodeCertAt (..),
    decodeCertBits (..),
    decodeCertCons1 (..),
    decodeCertCons2 (..),
    decodeCertFinish (..),
    decodeFSubst1 (..),
    decodeFSubst2 (..),
    decodeFSubst3 (..),
    decodeFSubstAt (..),
    decodeFormArr1 (..),
    decodeFormArr2 (..),
    decodeFormAt (..),
    decodeFormAtom (..),
    decodeNatAt (..),
    decodeNatSucc (..),
    decodeStepAt (..),
    decodeStepF1 (..),
    decodeStepF2 (..),
    decodeStepF2B (..),
    decodeStepF3 (..),
    decodeStepF3B (..),
    decodeStepF3C (..),
    decodeStepN2 (..),
    decodeStepN2B (..),
    decodeStepSubst1 (..),
    decodeStepSubst2 (..),
    encodeCertAcc (..),
    encodeCertBits (..),
    encodeFSubstAcc (..),
    encodeFormAcc (..),
    encodeNatAcc (..),
    encodeStepAcc (..),
    formBitLen (..),
    fsubstBitLen (..),
    headForm (..),
    lookupForm (..),
    mkStepF2 (..),
    mkStepF3 (..),
    mkStepN2 (..),
    natBitLen (..),
    stepBitLen (..),
 )
import DHCore.Dep.Hilbert.Detachment (condensedDetachSound, eqFormSound, hilbertApp)
import DHCore.Dep.Hilbert.Syntax (
    FSubst (..),
    Form (..),
    HTerm (..),
    Tier (..),
    applyFSubst (..),
    condensedDetach (..),
    eqForm (..),
 )
import DHCore.Dep.Sig (Is (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (leRefl)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

{- Note [Verified flat-step proof certificates and DAG sharing]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A flat-step 'HilbertCert' separates proof representation from proof checking:

  1. Proof sharing (DAGs): every verified formula is pushed onto the head of
     the proved tape @tape :: List Form@ and referenced by reverse index @Nat@.
     Reusing a proved lemma @k@ times costs only @O(k)@ tape lookups instead of
     duplicating an exponential tree.
  2. Condensed Detachment (Rule D): an 'HSCD i j' step omits all intermediate
     formula instantiations and asks the checker to compute the principal MGU
     via 'condensedDetach' (Meredith 1953; Hindley & Meredith 1990).
  3. Zero-trust verification: 'checkHilbertCertSound' maps any accepting
     execution of the ~60-line total checker 'checkHilbertCert' directly into a
     closed 'Hilbert' derivation in the requested substructural tier
     (@BCI@, @BCK@, @BCIW@, or @SK@).
  4. Prefix-free binary wire format: 'certBitsRoundTrip' proves exact
     invertibility of 'encodeCertBits' and 'decodeCertBits' for every
     certificate without length prefixes or escape bytes.
-}

reveal :: foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

--------------------------------------------------------------------------------
-- Part 1: Soundness of the linear-time flat-step verifier
--------------------------------------------------------------------------------

-- | Closed 'Hilbert' derivation in tier @t@ with its extracted combinator term.
type SomeClosedHilbert :: Tier -> Form -> Type
data SomeClosedHilbert t f where
    MkSomeClosedHilbert :: Is (e :: HTerm) -> Hilbert t e f -> SomeClosedHilbert t f

-- | Invariant: every formula currently on the checker's tape has a closed derivation.
type ProvedTape :: Tier -> List Form -> Type
data ProvedTape t tape where
    PTNil :: ProvedTape t []
    PTCons :: SomeClosedHilbert t f -> ProvedTape t fs -> ProvedTape t (f : fs)

-- | Looking up a formula on a verified tape yields a closed derivation.
lookupTapeSound ::
    forall (t :: Tier).
    foreach (i :: Nat) (tape :: List Form) (f :: Form) ->
    ProvedTape t tape ->
    lookupForm i tape :~: Just f ->
    SomeClosedHilbert t f
lookupTapeSound _ [] _ PTNil eq = case eq of {}
lookupTapeSound Zero (_ : _) _ (PTCons h _) Refl = h
lookupTapeSound (Succ i) (_ : fs) f (PTCons _ rest) eq = lookupTapeSound i fs f rest eq

-- | Soundness of 'checkMPArgs'.
checkMPArgsSound ::
    forall (t :: Tier).
    foreach (a :: Form) (b :: Form) (a' :: Form) (ok :: Bool) (f :: Form) ->
    SomeClosedHilbert t (FArr a b) ->
    SomeClosedHilbert t a' ->
    eqForm a a' :~: ok ->
    checkMPArgs a b ok :~: Just f ->
    SomeClosedHilbert t f
checkMPArgsSound _ _ _ False _ _ _ _ eq = case eq of {}
checkMPArgsSound a _ a' True _ (MkSomeClosedHilbert (Is ef) hf) (MkSomeClosedHilbert (Is ea) ha) eqA Refl =
    case eqFormSound a a' eqA of
        Refl -> MkSomeClosedHilbert (Is (HApp ef ea)) (hilbertApp hf ha)

-- | Soundness of 'checkMP'.
checkMPSound ::
    forall (t :: Tier).
    foreach (i :: Nat) (j :: Nat) (tape :: List Form) (f :: Form) ->
    ProvedTape t tape ->
    checkMP (lookupForm i tape) (lookupForm j tape) :~: Just f ->
    SomeClosedHilbert t f
checkMPSound i j tape f pt eq = case reveal (lookupForm i tape) of
    Reveal Nothing eqI -> case eqI of Refl -> case eq of {}
    Reveal (Just (FAtom _)) eqI -> case eqI of Refl -> case eq of {}
    Reveal (Just (FArr a b)) eqI -> case eqI of
        Refl -> case reveal (lookupForm j tape) of
            Reveal Nothing eqJ -> case eqJ of Refl -> case eq of {}
            Reveal (Just a') eqJ -> case eqJ of
                Refl ->
                    checkMPArgsSound
                        a
                        b
                        a'
                        (eqForm a a')
                        f
                        (lookupTapeSound i tape (FArr a b) pt eqI)
                        (lookupTapeSound j tape a' pt eqJ)
                        Refl
                        eq

-- | Soundness of 'checkCDArgs' via Hindley-Meredith 'condensedDetachSound'.
checkCDArgsSound ::
    forall (t :: Tier).
    foreach (maj :: Form) (minF :: Form) (f :: Form) ->
    SomeClosedHilbert t maj ->
    SomeClosedHilbert t minF ->
    checkCDArgs maj minF :~: Just f ->
    SomeClosedHilbert t f
checkCDArgsSound maj minF f (MkSomeClosedHilbert (Is e1) h1) (MkSomeClosedHilbert (Is e2) h2) eq =
    MkSomeClosedHilbert (Is (HApp e1 e2)) (condensedDetachSound maj minF f h1 h2 eq)

-- | Soundness of 'checkCD'.
checkCDSound ::
    forall (t :: Tier).
    foreach (i :: Nat) (j :: Nat) (tape :: List Form) (f :: Form) ->
    ProvedTape t tape ->
    checkCD (lookupForm i tape) (lookupForm j tape) :~: Just f ->
    SomeClosedHilbert t f
checkCDSound i j tape f pt eq = case reveal (lookupForm i tape) of
    Reveal Nothing eqI -> case eqI of Refl -> case eq of {}
    Reveal (Just maj) eqI -> case eqI of
        Refl -> case reveal (lookupForm j tape) of
            Reveal Nothing eqJ -> case eqJ of Refl -> case eq of {}
            Reveal (Just minF) eqJ -> case eqJ of
                Refl ->
                    checkCDArgsSound
                        maj
                        minF
                        f
                        (lookupTapeSound i tape maj pt eqI)
                        (lookupTapeSound j tape minF pt eqJ)
                        eq

-- | Soundness of 'checkSubstArg' via 'substHilbert'.
checkSubstArgSound ::
    forall (t :: Tier).
    foreach (i :: Nat) (s :: FSubst) (tape :: List Form) (f :: Form) ->
    ProvedTape t tape ->
    checkSubstArg s (lookupForm i tape) :~: Just f ->
    SomeClosedHilbert t f
checkSubstArgSound i s tape _ pt eq = case reveal (lookupForm i tape) of
    Reveal Nothing eqI -> case eqI of Refl -> case eq of {}
    Reveal (Just f0) eqI -> case eqI of
        Refl -> case eq of
            Refl -> case lookupTapeSound i tape f0 pt eqI of
                MkSomeClosedHilbert (Is e0) h0 ->
                    MkSomeClosedHilbert (Is e0) (substHilbert s h0)

-- | Soundness of a single 'HilbertStep' against a verified tape across all 4 tiers.
checkStepSound ::
    foreach (tier :: Tier) (tape :: List Form) (st :: HilbertStep) (f :: Form) ->
    ProvedTape tier tape ->
    checkStep tier tape st :~: Just f ->
    SomeClosedHilbert tier f
checkStepSound tier _ (HSB _ _ _) _ _ Refl = case tier of
    TierBCI -> MkSomeClosedHilbert (Is HB) (MkHilbertBCI (HBBCI AENil))
    TierBCK -> MkSomeClosedHilbert (Is HB) (MkHilbertBCK HBBCK)
    TierBCIW -> MkSomeClosedHilbert (Is HB) (MkHilbertBCIW (HBBCIW AENil))
    TierSK -> MkSomeClosedHilbert (Is (HApp (HApp HS (HApp HK HS)) HK)) (MkHilbertSK hBSK)
checkStepSound tier _ (HSC _ _ _) _ _ Refl = case tier of
    TierBCI -> MkSomeClosedHilbert (Is HC) (MkHilbertBCI (HCBCI AENil))
    TierBCK -> MkSomeClosedHilbert (Is HC) (MkHilbertBCK HCBCK)
    TierBCIW -> MkSomeClosedHilbert (Is HC) (MkHilbertBCIW (HCBCIW AENil))
    TierSK ->
        MkSomeClosedHilbert
            (Is (HApp (HApp HS (HApp (HApp (HApp (HApp HS (HApp HK HS)) HK) (HApp (HApp HS (HApp HK HS)) HK)) HS)) (HApp HK HK)))
            (MkHilbertSK hCSK)
checkStepSound tier _ (HSI _) _ _ Refl = case tier of
    TierBCI -> MkSomeClosedHilbert (Is HI) (MkHilbertBCI (HIBCI AENil))
    TierBCK -> MkSomeClosedHilbert (Is (HApp (HApp HC HK) HK)) (MkHilbertBCK (hIBCK LSNil))
    TierBCIW -> MkSomeClosedHilbert (Is HI) (MkHilbertBCIW (HIBCIW AENil))
    TierSK -> MkSomeClosedHilbert (Is (HApp (HApp HS HK) HK)) (MkHilbertSK hISK)
checkStepSound tier _ (HSK _ _) _ _ eq = case tier of
    TierBCI -> case eq of {}
    TierBCK -> case eq of Refl -> MkSomeClosedHilbert (Is HK) (MkHilbertBCK HKBCK)
    TierBCIW -> case eq of {}
    TierSK -> case eq of Refl -> MkSomeClosedHilbert (Is HK) (MkHilbertSK HKSK)
checkStepSound tier _ (HSW _ _) _ _ eq = case tier of
    TierBCI -> case eq of {}
    TierBCK -> case eq of {}
    TierBCIW -> case eq of Refl -> MkSomeClosedHilbert (Is HW) (MkHilbertBCIW (HWBCIW AENil))
    TierSK -> case eq of Refl -> MkSomeClosedHilbert (Is (HApp (HApp HS HS) (HApp HK (HApp (HApp HS HK) HK)))) (MkHilbertSK hWSK)
checkStepSound tier _ (HSS _ _ _) _ _ eq = case tier of
    TierBCI -> case eq of {}
    TierBCK -> case eq of {}
    TierBCIW -> case eq of {}
    TierSK -> case eq of Refl -> MkSomeClosedHilbert (Is HS) (MkHilbertSK HSSK)
checkStepSound _ tape (HSSubst i s) f pt eq = checkSubstArgSound i s tape f pt eq
checkStepSound _ tape (HSMP i j) f pt eq = checkMPSound i j tape f pt eq
checkStepSound _ tape (HSCD i j) f pt eq = checkCDSound i j tape f pt eq

-- | Soundness of stepping 'checkHilbertNext'.
checkHilbertNextSound ::
    foreach (tier :: Tier) (tape :: List Form) (st :: HilbertStep) (rest :: HilbertCert) (mf :: Maybe Form) (res :: Form) ->
    ProvedTape tier tape ->
    checkStep tier tape st :~: mf ->
    checkHilbertNext tier tape rest mf :~: Just res ->
    SomeClosedHilbert tier res
checkHilbertNextSound _ _ _ _ Nothing _ _ _ eq = case eq of {}
checkHilbertNextSound tier tape st rest (Just f0) res pt eqSt eqNext =
    checkHilbertStepsSound tier (f0 : tape) rest res (PTCons (checkStepSound tier tape st f0 pt eqSt) pt) eqNext

-- | Soundness of verifying a sequence of flat proof steps against a verified tape.
checkHilbertStepsSound ::
    foreach (tier :: Tier) (tape :: List Form) (cert :: HilbertCert) (res :: Form) ->
    ProvedTape tier tape ->
    checkHilbertSteps tier tape cert :~: Just res ->
    SomeClosedHilbert tier res
checkHilbertStepsSound _ tape [] _ pt eq = case tape of
    [] -> case eq of {}
    (_ : _) -> case pt of
        PTCons h _ -> case eq of Refl -> h
checkHilbertStepsSound tier tape (st : rest) res pt eq =
    checkHilbertNextSound tier tape st rest (checkStep tier tape st) res pt Refl eq

{- | Main soundness theorem for flat-step Hilbert / MM0-style proof certificates:
every certificate accepted by 'checkHilbertCert' yields a closed kernel 'Hilbert'
derivation in the requested substructural tier (@BCI@, @BCK@, @BCIW@, or @SK@).
-}
checkHilbertCertSound ::
    foreach (tier :: Tier) (cert :: HilbertCert) (res :: Form) ->
    checkHilbertCert tier cert :~: Just res ->
    SomeClosedHilbert tier res
checkHilbertCertSound tier cert res eq = checkHilbertStepsSound tier [] cert res PTNil eq

--------------------------------------------------------------------------------
-- Part 2: Exact prefix bit-length and lossless codec round-trip
--------------------------------------------------------------------------------

leAddL :: foreach (a :: Nat) (b :: Nat) -> LE b (plus a b)
leAddL Zero b = leRefl b
leAddL (Succ a) b = leSuccR (leAddL a b)

leAddR :: foreach (a :: Nat) (b :: Nat) -> LE a (plus a b)
leAddR Zero _ = LEZero
leAddR (Succ a) b = LESucc (leAddR a b)

-- | Exact bit length of 'encodeNatAcc'.
lenEncodeNatAcc ::
    foreach (n :: Nat) (acc :: List Bit) ->
    lenBits (encodeNatAcc n acc) :~: plus (natBitLen n) (lenBits acc)
lenEncodeNatAcc Zero _ = Refl
lenEncodeNatAcc (Succ n) acc = case lenEncodeNatAcc n acc of Refl -> Refl

-- | Exact bit length of 'encodeFormAcc'.
lenEncodeFormAcc ::
    foreach (f :: Form) (acc :: List Bit) ->
    lenBits (encodeFormAcc f acc) :~: plus (formBitLen f) (lenBits acc)
lenEncodeFormAcc (FAtom n) acc = case lenEncodeNatAcc n acc of Refl -> Refl
lenEncodeFormAcc (FArr a b) acc =
    case lenEncodeFormAcc a (encodeFormAcc b acc) of
        Refl -> case lenEncodeFormAcc b acc of
            Refl -> case plusAssoc (formBitLen a) (formBitLen b) (lenBits acc) of Refl -> Refl

-- | Exact bit length of 'encodeFSubstAcc'.
lenEncodeFSubstAcc ::
    foreach (s :: FSubst) (acc :: List Bit) ->
    lenBits (encodeFSubstAcc s acc) :~: plus (fsubstBitLen s) (lenBits acc)
lenEncodeFSubstAcc FSNil _ = Refl
lenEncodeFSubstAcc (FSCons x f rest) acc =
    case lenEncodeNatAcc x (encodeFormAcc f (encodeFSubstAcc rest acc)) of
        Refl -> case lenEncodeFormAcc f (encodeFSubstAcc rest acc) of
            Refl -> case lenEncodeFSubstAcc rest acc of
                Refl -> case plusAssoc (formBitLen f) (fsubstBitLen rest) (lenBits acc) of
                    Refl -> case plusAssoc (natBitLen x) (plus (formBitLen f) (fsubstBitLen rest)) (lenBits acc) of
                        Refl -> Refl

-- | Exact bit length of 'encodeStepAcc'.
lenEncodeStepAcc ::
    foreach (st :: HilbertStep) (acc :: List Bit) ->
    lenBits (encodeStepAcc st acc) :~: plus (stepBitLen st) (lenBits acc)
lenEncodeStepAcc (HSB a b c) acc =
    case lenEncodeFormAcc a (encodeFormAcc b (encodeFormAcc c acc)) of
        Refl -> case lenEncodeFormAcc b (encodeFormAcc c acc) of
            Refl -> case lenEncodeFormAcc c acc of
                Refl -> case plusAssoc (formBitLen b) (formBitLen c) (lenBits acc) of
                    Refl -> case plusAssoc (formBitLen a) (plus (formBitLen b) (formBitLen c)) (lenBits acc) of
                        Refl -> Refl
lenEncodeStepAcc (HSC a b c) acc =
    case lenEncodeFormAcc a (encodeFormAcc b (encodeFormAcc c acc)) of
        Refl -> case lenEncodeFormAcc b (encodeFormAcc c acc) of
            Refl -> case lenEncodeFormAcc c acc of
                Refl -> case plusAssoc (formBitLen b) (formBitLen c) (lenBits acc) of
                    Refl -> case plusAssoc (formBitLen a) (plus (formBitLen b) (formBitLen c)) (lenBits acc) of
                        Refl -> Refl
lenEncodeStepAcc (HSI a) acc = case lenEncodeFormAcc a acc of Refl -> Refl
lenEncodeStepAcc (HSK a b) acc =
    case lenEncodeFormAcc a (encodeFormAcc b acc) of
        Refl -> case lenEncodeFormAcc b acc of
            Refl -> case plusAssoc (formBitLen a) (formBitLen b) (lenBits acc) of Refl -> Refl
lenEncodeStepAcc (HSW a b) acc =
    case lenEncodeFormAcc a (encodeFormAcc b acc) of
        Refl -> case lenEncodeFormAcc b acc of
            Refl -> case plusAssoc (formBitLen a) (formBitLen b) (lenBits acc) of Refl -> Refl
lenEncodeStepAcc (HSS a b c) acc =
    case lenEncodeFormAcc a (encodeFormAcc b (encodeFormAcc c acc)) of
        Refl -> case lenEncodeFormAcc b (encodeFormAcc c acc) of
            Refl -> case lenEncodeFormAcc c acc of
                Refl -> case plusAssoc (formBitLen b) (formBitLen c) (lenBits acc) of
                    Refl -> case plusAssoc (formBitLen a) (plus (formBitLen b) (formBitLen c)) (lenBits acc) of
                        Refl -> Refl
lenEncodeStepAcc (HSSubst i s) acc =
    case lenEncodeNatAcc i (encodeFSubstAcc s acc) of
        Refl -> case lenEncodeFSubstAcc s acc of
            Refl -> case plusAssoc (natBitLen i) (fsubstBitLen s) (lenBits acc) of Refl -> Refl
lenEncodeStepAcc (HSMP i j) acc =
    case lenEncodeNatAcc i (encodeNatAcc j acc) of
        Refl -> case lenEncodeNatAcc j acc of
            Refl -> case plusAssoc (natBitLen i) (natBitLen j) (lenBits acc) of Refl -> Refl
lenEncodeStepAcc (HSCD i j) acc =
    case lenEncodeNatAcc i (encodeNatAcc j acc) of
        Refl -> case lenEncodeNatAcc j acc of
            Refl -> case plusAssoc (natBitLen i) (natBitLen j) (lenBits acc) of Refl -> Refl

-- | Exact bit length of 'encodeCertAcc'.
lenEncodeCertAcc ::
    foreach (c :: HilbertCert) (acc :: List Bit) ->
    lenBits (encodeCertAcc c acc) :~: plus (certBitLen c) (lenBits acc)
lenEncodeCertAcc [] _ = Refl
lenEncodeCertAcc (st : rest) acc =
    case lenEncodeStepAcc st (encodeCertAcc rest acc) of
        Refl -> case lenEncodeCertAcc rest acc of
            Refl -> case plusAssoc (stepBitLen st) (certBitLen rest) (lenBits acc) of Refl -> Refl

-- | Exact bit length of 'encodeCertBits' equals 'certBitLen'.
certBitLenExact :: foreach (c :: HilbertCert) -> lenBits (encodeCertBits c) :~: certBitLen c
certBitLenExact c = case lenEncodeCertAcc c [] of Refl -> plusZeroR (certBitLen c)

-- | Fuel-bounded prefix decoding of 'Nat' recovers @(n, rest)@.
decodeNatAtFuel ::
    foreach (n :: Nat) (fuel :: Nat) (rest :: List Bit) ->
    LE (natBitLen n) fuel ->
    decodeNatAt fuel (encodeNatAcc n rest) :~: Just (n, rest)
decodeNatAtFuel Zero Zero _ le = case le of {}
decodeNatAtFuel Zero (Succ _) _ _ = Refl
decodeNatAtFuel (Succ _) Zero _ le = case le of {}
decodeNatAtFuel (Succ n) (Succ k) rest (LESucc le) =
    case decodeNatAtFuel n k rest le of Refl -> Refl

-- | Fuel-bounded prefix decoding of 'Form' recovers @(f, rest)@.
decodeFormAtFuel ::
    foreach (f :: Form) (fuel :: Nat) (rest :: List Bit) ->
    LE (formBitLen f) fuel ->
    decodeFormAt fuel (encodeFormAcc f rest) :~: Just (f, rest)
decodeFormAtFuel (FAtom _) Zero _ le = case le of {}
decodeFormAtFuel (FAtom n) (Succ k) rest (LESucc le) =
    case decodeNatAtFuel n k rest le of Refl -> Refl
decodeFormAtFuel (FArr _ _) Zero _ le = case le of {}
decodeFormAtFuel (FArr a b) (Succ k) rest (LESucc le) =
    let leA = leTrans (leAddR (formBitLen a) (formBitLen b)) le
        leB = leTrans (leAddL (formBitLen a) (formBitLen b)) le
     in case decodeFormAtFuel a k (encodeFormAcc b rest) leA of
            Refl -> case decodeFormAtFuel b k rest leB of Refl -> Refl

-- | Fuel-bounded prefix decoding of 'FSubst' recovers @(s, rest)@.
decodeFSubstAtFuel ::
    foreach (s :: FSubst) (fuel :: Nat) (rest :: List Bit) ->
    LE (fsubstBitLen s) fuel ->
    decodeFSubstAt fuel (encodeFSubstAcc s rest) :~: Just (s, rest)
decodeFSubstAtFuel FSNil Zero _ le = case le of {}
decodeFSubstAtFuel FSNil (Succ _) _ _ = Refl
decodeFSubstAtFuel (FSCons _ _ _) Zero _ le = case le of {}
decodeFSubstAtFuel (FSCons x f s) (Succ k) rest (LESucc le) =
    let leX = leTrans (leAddR (natBitLen x) (plus (formBitLen f) (fsubstBitLen s))) le
        leRest1 = leTrans (leAddL (natBitLen x) (plus (formBitLen f) (fsubstBitLen s))) le
        leF = leTrans (leAddR (formBitLen f) (fsubstBitLen s)) leRest1
        leS = leTrans (leAddL (formBitLen f) (fsubstBitLen s)) leRest1
     in case decodeNatAtFuel x k (encodeFormAcc f (encodeFSubstAcc s rest)) leX of
            Refl -> case decodeFormAtFuel f k (encodeFSubstAcc s rest) leF of
                Refl -> case decodeFSubstAtFuel s k rest leS of Refl -> Refl

drop4LE :: foreach (m :: Nat) (k :: Nat) -> LE (Succ (Succ (Succ (Succ m)))) k -> LE m k
drop4LE m _ le = leTrans (leSuccR (leSuccR (leSuccR (leSuccR (leRefl m))))) le

-- | Fuel-bounded prefix decoding of 'HilbertStep' recovers @(st, rest)@.
decodeStepAtFuel ::
    foreach (st :: HilbertStep) (fuel :: Nat) (rest :: List Bit) ->
    LE (stepBitLen st) fuel ->
    decodeStepAt fuel (encodeStepAcc st rest) :~: Just (st, rest)
decodeStepAtFuel (HSB a b c) fuel rest le0 =
    let le = drop4LE (plus (formBitLen a) (plus (formBitLen b) (formBitLen c))) fuel le0
        leA = leTrans (leAddR (formBitLen a) (plus (formBitLen b) (formBitLen c))) le
        leBC = leTrans (leAddL (formBitLen a) (plus (formBitLen b) (formBitLen c))) le
        leB = leTrans (leAddR (formBitLen b) (formBitLen c)) leBC
        leC = leTrans (leAddL (formBitLen b) (formBitLen c)) leBC
     in case decodeFormAtFuel a fuel (encodeFormAcc b (encodeFormAcc c rest)) leA of
            Refl -> case decodeFormAtFuel b fuel (encodeFormAcc c rest) leB of
                Refl -> case decodeFormAtFuel c fuel rest leC of Refl -> Refl
decodeStepAtFuel (HSC a b c) fuel rest le0 =
    let le = drop4LE (plus (formBitLen a) (plus (formBitLen b) (formBitLen c))) fuel le0
        leA = leTrans (leAddR (formBitLen a) (plus (formBitLen b) (formBitLen c))) le
        leBC = leTrans (leAddL (formBitLen a) (plus (formBitLen b) (formBitLen c))) le
        leB = leTrans (leAddR (formBitLen b) (formBitLen c)) leBC
        leC = leTrans (leAddL (formBitLen b) (formBitLen c)) leBC
     in case decodeFormAtFuel a fuel (encodeFormAcc b (encodeFormAcc c rest)) leA of
            Refl -> case decodeFormAtFuel b fuel (encodeFormAcc c rest) leB of
                Refl -> case decodeFormAtFuel c fuel rest leC of Refl -> Refl
decodeStepAtFuel (HSI a) fuel rest le0 =
    case decodeFormAtFuel a fuel rest (drop4LE (formBitLen a) fuel le0) of Refl -> Refl
decodeStepAtFuel (HSK a b) fuel rest le0 =
    let le = drop4LE (plus (formBitLen a) (formBitLen b)) fuel le0
        leA = leTrans (leAddR (formBitLen a) (formBitLen b)) le
        leB = leTrans (leAddL (formBitLen a) (formBitLen b)) le
     in case decodeFormAtFuel a fuel (encodeFormAcc b rest) leA of
            Refl -> case decodeFormAtFuel b fuel rest leB of Refl -> Refl
decodeStepAtFuel (HSW a b) fuel rest le0 =
    let le = drop4LE (plus (formBitLen a) (formBitLen b)) fuel le0
        leA = leTrans (leAddR (formBitLen a) (formBitLen b)) le
        leB = leTrans (leAddL (formBitLen a) (formBitLen b)) le
     in case decodeFormAtFuel a fuel (encodeFormAcc b rest) leA of
            Refl -> case decodeFormAtFuel b fuel rest leB of Refl -> Refl
decodeStepAtFuel (HSS a b c) fuel rest le0 =
    let le = drop4LE (plus (formBitLen a) (plus (formBitLen b) (formBitLen c))) fuel le0
        leA = leTrans (leAddR (formBitLen a) (plus (formBitLen b) (formBitLen c))) le
        leBC = leTrans (leAddL (formBitLen a) (plus (formBitLen b) (formBitLen c))) le
        leB = leTrans (leAddR (formBitLen b) (formBitLen c)) leBC
        leC = leTrans (leAddL (formBitLen b) (formBitLen c)) leBC
     in case decodeFormAtFuel a fuel (encodeFormAcc b (encodeFormAcc c rest)) leA of
            Refl -> case decodeFormAtFuel b fuel (encodeFormAcc c rest) leB of
                Refl -> case decodeFormAtFuel c fuel rest leC of Refl -> Refl
decodeStepAtFuel (HSSubst i s) fuel rest le0 =
    let le = drop4LE (plus (natBitLen i) (fsubstBitLen s)) fuel le0
        leI = leTrans (leAddR (natBitLen i) (fsubstBitLen s)) le
        leS = leTrans (leAddL (natBitLen i) (fsubstBitLen s)) le
     in case decodeNatAtFuel i fuel (encodeFSubstAcc s rest) leI of
            Refl -> case decodeFSubstAtFuel s fuel rest leS of Refl -> Refl
decodeStepAtFuel (HSMP i j) fuel rest le0 =
    let le = drop4LE (plus (natBitLen i) (natBitLen j)) fuel le0
        leI = leTrans (leAddR (natBitLen i) (natBitLen j)) le
        leJ = leTrans (leAddL (natBitLen i) (natBitLen j)) le
     in case decodeNatAtFuel i fuel (encodeNatAcc j rest) leI of
            Refl -> case decodeNatAtFuel j fuel rest leJ of Refl -> Refl
decodeStepAtFuel (HSCD i j) fuel rest le0 =
    let le = drop4LE (plus (natBitLen i) (natBitLen j)) fuel le0
        leI = leTrans (leAddR (natBitLen i) (natBitLen j)) le
        leJ = leTrans (leAddL (natBitLen i) (natBitLen j)) le
     in case decodeNatAtFuel i fuel (encodeNatAcc j rest) leI of
            Refl -> case decodeNatAtFuel j fuel rest leJ of Refl -> Refl

-- | Fuel-bounded prefix decoding of 'HilbertCert' recovers @(cert, rest)@.
decodeCertAtFuel ::
    foreach (c :: HilbertCert) (fuel :: Nat) (rest :: List Bit) ->
    LE (certBitLen c) fuel ->
    decodeCertAt fuel (encodeCertAcc c rest) :~: Just (c, rest)
decodeCertAtFuel [] Zero _ le = case le of {}
decodeCertAtFuel [] (Succ _) _ _ = Refl
decodeCertAtFuel (_ : _) Zero _ le = case le of {}
decodeCertAtFuel (st : cs) (Succ k) rest (LESucc le) =
    let leSt = leTrans (leAddR (stepBitLen st) (certBitLen cs)) le
        leCs = leTrans (leAddL (stepBitLen st) (certBitLen cs)) le
     in case decodeStepAtFuel st k (encodeCertAcc cs rest) leSt of
            Refl -> case decodeCertAtFuel cs k rest leCs of Refl -> Refl

-- | Exact prefix-free round-trip theorem for every Hilbert proof certificate.
certBitsRoundTrip :: foreach (c :: HilbertCert) -> decodeCertBits (encodeCertBits c) :~: Just c
certBitsRoundTrip c = case certBitLenExact c of
    Refl -> case decodeCertAtFuel c (certBitLen c) [] (leRefl (certBitLen c)) of
        Refl -> Refl

--------------------------------------------------------------------------------
-- Part 3: Canonical compact Hilbert / Condensed Detachment certificates
--------------------------------------------------------------------------------

-- | 1-step linear @BCI@ certificate for @a0 -> a0@.
certIdentityBCI :: HilbertCert
certIdentityBCI = [HSI (FAtom Zero)]

-- | 4-step pure @{S, K}@ Condensed Detachment certificate deriving @a -> a@ via @D(D(S, K), K)@.
certIdentitySK :: HilbertCert
certIdentitySK =
    [ HSS (FAtom Zero) (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero)))
    , HSK (FAtom Zero) (FAtom (Succ Zero))
    , HSCD (Succ Zero) Zero
    , HSCD Zero (Succ Zero)
    ]

-- | 2-step DAG @BCI@ Condensed Detachment certificate deriving @D(B, B)@ (reusing step 0 twice!).
certComposeBB_BCI :: HilbertCert
certComposeBB_BCI =
    [ HSB (FAtom Zero) (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero)))
    , HSCD Zero Zero
    ]
