{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Machine-checked soundness and bijective-base-2 bit-codec invertibility for
the logic-agnostic flat DAG Edinburgh LF checker ("DHCore.Dep.Hilbert.LFDagSyntax"):

  * Structural acyclicity ('TapeAcyclic') and soundness of O(1) hash-consed
    DAG equality ('eqDagObjSound', 'eqDagFamSound') against specification
    unfolding ('unfoldObj', 'unfoldFam').
  * Soundness bridge ('checkLFDagToLF') proving that every flat DAG accepted
    by 'checkLFDag' unfolds to a declarative 'HasLFType' derivation in
    "DHCore.Dep.Hilbert.LF" for ANY 'LFSig' (with zero edits to "LFSyntax").
  * Exact O(log n) bijective-base-2 bit-length and lossless round-trip
    ('lfDagBitLenExact', 'lfDagBitsRoundTrip').

See Note [Flat DAG LF certificates and linear-time checking] and
Note [Flat DAG LF vs MM0] in "DHCore.Dep.Hilbert.LFDagSyntax".
-}
module DHCore.Dep.Hilbert.LFDag (
    -- * Acyclicity and specification unfolding lemmas
    LEInc (..),
    DRefsBelow (..),
    FamRefsBelow (..),
    TapeAcyclic (..),
    weakenDRB,
    weakenFRB,
    substDRBObj,
    substDRBFam,
    liftFamZeroRefs,
    lookupDagLT,
    substDRefAboveObj,
    substDRefAboveFam,
    substDRefAboveObjInc,
    substDRefAboveFamInc,
    unfoldLiftObj,
    unfoldLiftFam,
    unfoldObjCon,
    unfoldObjVar,
    unfoldObjApp,
    unfoldFamCon,
    unfoldFamPi,
    unfoldFamApp,
    unfoldLookupObj,
    unfoldSubstDagObj,
    unfoldSubstDagFam,
    ltNotEq,
    eqDagObjSound,
    eqDagFamSound,
    eqNatRefl,

    -- * Verified DAG tape and soundness into declarative Edinburgh LF
    ValidDagTape (..),
    lookupValidDag,
    checkDagArgsSound,
    checkDagEntrySound,
    checkLFDagStepsSound,
    checkLFDagToLF,

    -- * Bijective-base-2 prefix bit codec exact length and round-trip
    divMod2Sound,
    divMod2LE,
    lenEncodeBinNatAt,
    lenEncodeNatListAcc,
    lenEncodeDagEntryAcc,
    lenEncodeLFDagAcc,
    lfDagBitLenExact,
    decodeBinNatAtFuel,
    decodeNatListAtFuel,
    decodeDagEntryAtFuel,
    decodeLFDagAtFuel,
    lfDagBitsRoundTrip,

    -- * Example flat DAG LF certificate in sigHilbertLF
    dagHilbertExample,
    dagHilbertExampleTy,
) where

import DHCore.Arith (LE (..), LTNat, leSuccR, leTrans)
import DHCore.Dep.EraseThm.CallByNeed (plusAssoc, plusZeroR)
import DHCore.Dep.Hilbert.BetaSyntax (Bit (..), lenBits (..))
import DHCore.Dep.Hilbert.LF (
    HasLFType (..),
    LookupFam (..),
    lookupFamSound,
 )
import DHCore.Dep.Hilbert.LFDagSyntax (
    DagFam (..),
    DagObj (..),
    DagSlot (..),
    EqTask (..),
    LFDag,
    LFDagEntry (..),
    binNatBitLen (..),
    binNatBitLenAt (..),
    binNatBitLenStep (..),
    checkDagArgs (..),
    checkDagArgsCheck (..),
    checkDagArgsLook (..),
    checkDagArgsSlot (..),
    checkDagEntry (..),
    checkDagEntryLift (..),
    checkDagEntryLook (..),
    checkLFDag (..),
    checkLFDagHead (..),
    checkLFDagList (..),
    checkLFDagNext (..),
    checkLFDagPair (..),
    checkLFDagRes (..),
    checkLFDagSteps (..),
    checkLFDagTarget (..),
    dagAppSpineAcc (..),
    dagEntryBitLen (..),
    dagFamSize (..),
    dagFamToLF (..),
    dagObjToLF (..),
    decodeBinNatAt (..),
    decodeBinNatStep (..),
    decodeDagEntry1 (..),
    decodeDagEntry2 (..),
    decodeDagEntryAt (..),
    decodeLFDagAt (..),
    decodeLFDagBits (..),
    decodeLFDagCons1 (..),
    decodeLFDagCons2 (..),
    decodeLFDagFinish (..),
    decodeNatListAt (..),
    decodeNatListCons1 (..),
    decodeNatListCons2 (..),
    divMod2 (..),
    divMod2Step (..),
    doubleNat (..),
    encodeBinNatAcc (..),
    encodeBinNatAt (..),
    encodeBinNatStep (..),
    encodeDagEntryAcc (..),
    encodeLFDagAcc (..),
    encodeLFDagBits (..),
    encodeNatListAcc (..),
    entryToDagObj (..),
    eqDagCont (..),
    eqDagExpandL (..),
    eqDagExpandR (..),
    eqDagFam (..),
    eqDagFuel (..),
    eqDagObj (..),
    eqDagRef (..),
    eqDagTasks (..),
    expandDagRef (..),
    lfDagBitLen (..),
    liftFam (..),
    liftFamApp (..),
    liftFamPi (..),
    liftObj (..),
    liftObjApp (..),
    lookupDag (..),
    lookupDagAt (..),
    natListBitLen (..),
    shiftDagObj (..),
    slotEntry (..),
    substDRefFam (..),
    substDRefMatch (..),
    substDRefObj (..),
    substDagFam (..),
    substDagObj (..),
    substDagVar (..),
    unfoldDag (..),
    unfoldDagEnd (..),
    unfoldDagGo (..),
    unfoldFam (..),
    unfoldObj (..),
 )
import DHCore.Dep.Hilbert.LFSyntax (
    LFFam (..),
    LFObj (..),
    LFSig (..),
    lookupFam (..),
    shiftObj (..),
    sigObjDecls (..),
    substFam (..),
    substObj (..),
 )
import DHCore.Dep.Hilbert.Syntax (andBool (..))
import DHCore.Dep.Sig (Is (..))
import DHCore.Type (thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import Data.Nat.Order.Dependent (leRefl)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

reveal :: forall {a :: Type}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

eqNatSound :: foreach (a :: Nat) (b :: Nat) -> eqNat a b :~: True -> a :~: b
eqNatSound Zero Zero _ = Refl
eqNatSound (Succ a) (Succ b) eq = case eqNatSound a b eq of Refl -> Refl
eqNatSound Zero (Succ _) eq = case eq of {}
eqNatSound (Succ _) Zero eq = case eq of {}

eqNatRefl :: foreach (a :: Nat) -> eqNat a a :~: True
eqNatRefl Zero = Refl
eqNatRefl (Succ a) = eqNatRefl a

eqNatLTFalse :: foreach (i :: Nat) (n :: Nat) -> LTNat i n -> eqNat i n :~: False
eqNatLTFalse Zero Zero lt = case lt of {}
eqNatLTFalse Zero (Succ _) _ = Refl
eqNatLTFalse (Succ _) Zero lt = case lt of {}
eqNatLTFalse (Succ i) (Succ n) (LESucc lt) = eqNatLTFalse i n lt

andBoolSound :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> Tuple2 (a :~: True) (b :~: True)
andBoolSound True True _ = (Refl, Refl)
andBoolSound True False eq = case eq of {}
andBoolSound False _ eq = case eq of {}

--------------------------------------------------------------------------------
-- Part 1: Acyclicity, specification unfolding, and eqDagObj/eqDagFam soundness
--------------------------------------------------------------------------------

-- | Witness that every 'DRef' in a 'DagObj' is strictly below @n@.
type DRefsBelow :: Nat -> DagObj -> Type
data DRefsBelow n obj where
    DRBVar :: DRefsBelow n (DVar x)
    DRBRef :: LTNat i n -> DRefsBelow n (DRef i)
    DRBCon :: DRefsBelow n (DCon c)
    DRBApp :: DRefsBelow n f -> DRefsBelow n a -> DRefsBelow n (DApp f a)

-- | Witness that every 'DRef' in a 'DagFam' is strictly below @n@.
type FamRefsBelow :: Nat -> DagFam -> Type
data FamRefsBelow n fam where
    FRBCon :: FamRefsBelow n (DFCon c)
    FRBPi :: FamRefsBelow n a -> FamRefsBelow n b -> FamRefsBelow n (DFPi a b)
    FRBApp :: FamRefsBelow n a -> DRefsBelow n m -> FamRefsBelow n (DFApp a m)

-- | Witness that every entry @k@ in a reverse tape only references nodes @< k@.
type TapeAcyclic :: Nat -> List DagSlot -> Type
data TapeAcyclic n tape where
    TANil :: TapeAcyclic Zero []
    TACons ::
        DRefsBelow n (entryToDagObj entry) ->
        TapeAcyclic n rest ->
        TapeAcyclic (Succ n) (MkDagSlot entry fam : rest)

-- | Lift a 'DRefsBelow' bound upward.
weakenDRB :: LE n m -> DRefsBelow n obj -> DRefsBelow m obj
weakenDRB _ DRBVar = DRBVar
weakenDRB le (DRBRef lt) = DRBRef (leTrans lt le)
weakenDRB _ DRBCon = DRBCon
weakenDRB le (DRBApp f a) = DRBApp (weakenDRB le f) (weakenDRB le a)

-- | Lift a 'FamRefsBelow' bound upward.
weakenFRB :: LE n m -> FamRefsBelow n fam -> FamRefsBelow m fam
weakenFRB _ FRBCon = FRBCon
weakenFRB le (FRBPi a b) = FRBPi (weakenFRB le a) (weakenFRB le b)
weakenFRB le (FRBApp a m) = FRBApp (weakenFRB le a) (weakenDRB le m)

-- | Right-incrementable @<=@ witness ('LEIncStep' is O(1) without traversing @LE@).
type LEInc :: Nat -> Nat -> Type
data LEInc a b where
    LEIncRefl :: LEInc a a
    LEIncStep :: LEInc a b -> LEInc a (Succ b)

leIncToLE :: foreach (a :: Nat) (b :: Nat) -> LEInc a b -> LE a b
leIncToLE a _ LEIncRefl = leRefl a
leIncToLE a (Succ b) (LEIncStep le) = leSuccR (leIncToLE a b le)

ltLEIncAbsurd :: forall r. foreach (a :: Nat) (b :: Nat) -> LTNat a b -> LEInc b a -> r
ltLEIncAbsurd a b lt le = case eqNatRefl a of
    eqT -> case eqNatLTFalse a a (leTrans lt (leIncToLE b a le)) of
        eqF -> case eqT of Refl -> case eqF of {}

eqNatLTInc ::
    foreach (r :: Nat) (i :: Nat) (k :: Nat) ->
    LTNat r i ->
    LEInc i k ->
    eqNat r k :~: False
eqNatLTInc r i k lt le = case reveal (eqNat r k) of
    Reveal False eqB -> eqB
    Reveal True eqB -> case eqNatSound r k eqB of
        Refl -> ltLEIncAbsurd r i lt le

-- | Any successful 'lookupDag' yields an index strictly below @n@.
lookupDagLT ::
    foreach (n :: Nat) (i :: Nat) (tape :: List DagSlot) (slot :: DagSlot) ->
    lookupDag n i tape :~: Just slot ->
    LTNat i n
lookupDagLT _ _ [] _ eq = case eq of {}
lookupDagLT Zero _ (_ : _) _ eq = case eq of {}
lookupDagLT (Succ n) i (_ : rest) slot eq = case reveal (eqNat i n) of
    Reveal True eqB -> case eqB of
        Refl -> case eqNatSound i n eqB of Refl -> leRefl (Succ n)
    Reveal False eqB -> case eqB of
        Refl -> leSuccR (lookupDagLT n i rest slot eq)

-- | Substituting a 'DRef' at or above bound @n@ leaves any 'DRefsBelow n' object unchanged.
substDRefAboveObj ::
    foreach (n :: Nat) (m :: Nat) (rep :: DagObj) (obj :: DagObj) ->
    LE n m ->
    DRefsBelow n obj ->
    substDRefObj m rep obj :~: obj
substDRefAboveObj _ _ _ (DVar _) _ DRBVar = Refl
substDRefAboveObj _ m _ (DRef i) le (DRBRef lt) = case reveal (eqNat i m) of
    Reveal False eqB -> case eqB of Refl -> Refl
    Reveal True eqB -> case eqNatSound i m eqB of
        Refl -> case eqNatRefl i of
            eqT -> case eqNatLTFalse i i (leTrans lt le) of
                eqF -> case eqT of Refl -> case eqF of {}
substDRefAboveObj _ _ _ (DCon _) _ DRBCon = Refl
substDRefAboveObj n m rep (DApp f a) le (DRBApp df da) =
    case substDRefAboveObj n m rep f le df of
        Refl -> case substDRefAboveObj n m rep a le da of Refl -> Refl

-- | Substituting a 'DRef' at or above bound @n@ leaves any 'FamRefsBelow n' family unchanged.
substDRefAboveFam ::
    foreach (n :: Nat) (m :: Nat) (rep :: DagObj) (fam :: DagFam) ->
    LE n m ->
    FamRefsBelow n fam ->
    substDRefFam m rep fam :~: fam
substDRefAboveFam _ _ _ (DFCon _) _ FRBCon = Refl
substDRefAboveFam n m rep (DFPi a b) le (FRBPi da db) =
    case substDRefAboveFam n m rep a le da of
        Refl -> case substDRefAboveFam n m rep b le db of Refl -> Refl
substDRefAboveFam n m rep (DFApp a obj) le (FRBApp da dm) =
    case substDRefAboveFam n m rep a le da of
        Refl -> case substDRefAboveObj n m rep obj le dm of Refl -> Refl

-- | Zero-allocation 'LEInc' version of 'substDRefAboveObj'.
substDRefAboveObjInc ::
    foreach (n :: Nat) (m :: Nat) (rep :: DagObj) (obj :: DagObj) ->
    LEInc n m ->
    DRefsBelow n obj ->
    substDRefObj m rep obj :~: obj
substDRefAboveObjInc _ _ _ (DVar _) _ DRBVar = Refl
substDRefAboveObjInc n m _ (DRef r) le (DRBRef lt) =
    case eqNatLTInc r n m lt le of Refl -> Refl
substDRefAboveObjInc _ _ _ (DCon _) _ DRBCon = Refl
substDRefAboveObjInc n m rep (DApp f a) le (DRBApp df da) =
    case substDRefAboveObjInc n m rep f le df of
        Refl -> case substDRefAboveObjInc n m rep a le da of Refl -> Refl

-- | Zero-allocation 'LEInc' version of 'substDRefAboveFam'.
substDRefAboveFamInc ::
    foreach (n :: Nat) (m :: Nat) (rep :: DagObj) (fam :: DagFam) ->
    LEInc n m ->
    FamRefsBelow n fam ->
    substDRefFam m rep fam :~: fam
substDRefAboveFamInc _ _ _ (DFCon _) _ FRBCon = Refl
substDRefAboveFamInc n m rep (DFPi a b) le (FRBPi da db) =
    case substDRefAboveFamInc n m rep a le da of
        Refl -> case substDRefAboveFamInc n m rep b le db of Refl -> Refl
substDRefAboveFamInc n m rep (DFApp a obj) le (FRBApp da dm) =
    case substDRefAboveFamInc n m rep a le da of
        Refl -> case substDRefAboveObjInc n m rep obj le dm of Refl -> Refl

-- | Any object lifted from a plain 'LFObj' has zero 'DRef's (hence 'DRefsBelow Zero').
liftObjZeroRefs ::
    foreach (m :: LFObj) (obj :: DagObj) ->
    liftObj m :~: Just obj ->
    Tuple2 (DRefsBelow Zero obj) (dagObjToLF obj :~: m)
liftObjZeroRefs (LOVar _) _ Refl = (DRBVar, Refl)
liftObjZeroRefs (LOCon _) _ Refl = (DRBCon, Refl)
liftObjZeroRefs (LOApp f a) _ eq = case reveal (liftObj f) of
    Reveal Nothing eqF -> case eqF of Refl -> case eq of {}
    Reveal (Just f') eqF -> case eqF of
        Refl -> case reveal (liftObj a) of
            Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
            Reveal (Just a') eqA -> case eqA of
                Refl -> case eq of
                    Refl -> case liftObjZeroRefs f f' eqF of
                        (df, ef) -> case liftObjZeroRefs a a' eqA of
                            (da, ea) -> case ef of
                                Refl -> case ea of Refl -> (DRBApp df da, Refl)
liftObjZeroRefs (LOLam _ _) _ eq = case eq of {}
liftObjZeroRefs (LOCast _ _) _ eq = case eq of {}

-- | Any family lifted from a plain 'LFFam' has zero 'DRef's.
liftFamZeroRefs ::
    foreach (fam :: LFFam) (dfam :: DagFam) ->
    liftFam fam :~: Just dfam ->
    Tuple2 (FamRefsBelow Zero dfam) (dagFamToLF dfam :~: fam)
liftFamZeroRefs (LFCon _) _ Refl = (FRBCon, Refl)
liftFamZeroRefs (LFPi a b) _ eq = case reveal (liftFam a) of
    Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
    Reveal (Just a') eqA -> case eqA of
        Refl -> case reveal (liftFam b) of
            Reveal Nothing eqB -> case eqB of Refl -> case eq of {}
            Reveal (Just b') eqB -> case eqB of
                Refl -> case eq of
                    Refl -> case liftFamZeroRefs a a' eqA of
                        (da, ea) -> case liftFamZeroRefs b b' eqB of
                            (db, eb) -> case ea of
                                Refl -> case eb of Refl -> (FRBPi da db, Refl)
liftFamZeroRefs (LFApp a m) _ eq = case reveal (liftFam a) of
    Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
    Reveal (Just a') eqA -> case eqA of
        Refl -> case reveal (liftObj m) of
            Reveal Nothing eqM -> case eqM of Refl -> case eq of {}
            Reveal (Just m') eqM -> case eqM of
                Refl -> case eq of
                    Refl -> case liftFamZeroRefs a a' eqA of
                        (da, ea) -> case liftObjZeroRefs m m' eqM of
                            (dm, em) -> case ea of
                                Refl -> case em of Refl -> (FRBApp da dm, Refl)

-- | Unfolding a reference-free 'DagObj' recovers 'dagObjToLF'.
unfoldZeroRefsObj ::
    foreach (n :: Nat) (tape :: List DagSlot) (obj :: DagObj) ->
    DRefsBelow Zero obj ->
    unfoldObj n tape obj :~: dagObjToLF obj
unfoldZeroRefsObj _ [] _ _ = Refl
unfoldZeroRefsObj Zero (_ : _) _ _ = Refl
unfoldZeroRefsObj (Succ n) (MkDagSlot entry _ : rest) obj drb =
    case substDRefAboveObj Zero n (entryToDagObj entry) obj LEZero drb of
        Refl -> unfoldZeroRefsObj n rest obj drb

-- | Unfolding a reference-free 'DagFam' recovers 'dagFamToLF'.
unfoldZeroRefsFam ::
    foreach (n :: Nat) (tape :: List DagSlot) (fam :: DagFam) ->
    FamRefsBelow Zero fam ->
    unfoldFam n tape fam :~: dagFamToLF fam
unfoldZeroRefsFam _ [] _ _ = Refl
unfoldZeroRefsFam Zero (_ : _) _ _ = Refl
unfoldZeroRefsFam (Succ n) (MkDagSlot entry _ : rest) fam frb =
    case substDRefAboveFam Zero n (entryToDagObj entry) fam LEZero frb of
        Refl -> unfoldZeroRefsFam n rest fam frb

-- | Unfolding a lifted 'LFObj' against any tape returns the original 'LFObj'.
unfoldLiftObj ::
    foreach (n :: Nat) (tape :: List DagSlot) (m :: LFObj) (obj :: DagObj) ->
    liftObj m :~: Just obj ->
    unfoldObj n tape obj :~: m
unfoldLiftObj n tape m obj eq = case liftObjZeroRefs m obj eq of
    (drb, eqLF) -> case unfoldZeroRefsObj n tape obj drb of
        Refl -> eqLF

-- | Unfolding a lifted 'LFFam' against any tape returns the original 'LFFam'.
unfoldLiftFam ::
    foreach (n :: Nat) (tape :: List DagSlot) (fam :: LFFam) (dfam :: DagFam) ->
    liftFam fam :~: Just dfam ->
    unfoldFam n tape dfam :~: fam
unfoldLiftFam n tape fam dfam eq = case liftFamZeroRefs fam dfam eq of
    (frb, eqLF) -> case unfoldZeroRefsFam n tape dfam frb of
        Refl -> eqLF

-- | Unfolding distributes over 'DApp'.
unfoldObjApp ::
    foreach (n :: Nat) (tape :: List DagSlot) (f :: DagObj) (a :: DagObj) ->
    unfoldObj n tape (DApp f a) :~: LOApp (unfoldObj n tape f) (unfoldObj n tape a)
unfoldObjApp _ [] _ _ = Refl
unfoldObjApp Zero (_ : _) _ _ = Refl
unfoldObjApp (Succ n) (MkDagSlot entry _ : rest) f a =
    unfoldObjApp n rest (substDRefObj n (entryToDagObj entry) f) (substDRefObj n (entryToDagObj entry) a)

-- | Unfolding distributes over 'DCon'.
unfoldObjCon :: foreach (n :: Nat) (tape :: List DagSlot) (c :: Nat) -> unfoldObj n tape (DCon c) :~: LOCon c
unfoldObjCon _ [] _ = Refl
unfoldObjCon Zero (_ : _) _ = Refl
unfoldObjCon (Succ n) (MkDagSlot _ _ : rest) c = unfoldObjCon n rest c

-- | Unfolding distributes over 'DVar'.
unfoldObjVar :: foreach (n :: Nat) (tape :: List DagSlot) (x :: Nat) -> unfoldObj n tape (DVar x) :~: LOVar x
unfoldObjVar _ [] _ = Refl
unfoldObjVar Zero (_ : _) _ = Refl
unfoldObjVar (Succ n) (MkDagSlot _ _ : rest) x = unfoldObjVar n rest x

-- | Unfolding distributes over 'DFCon'.
unfoldFamCon :: foreach (n :: Nat) (tape :: List DagSlot) (c :: Nat) -> unfoldFam n tape (DFCon c) :~: LFCon c
unfoldFamCon _ [] _ = Refl
unfoldFamCon Zero (_ : _) _ = Refl
unfoldFamCon (Succ n) (MkDagSlot _ _ : rest) c = unfoldFamCon n rest c

-- | Unfolding distributes over 'DFPi'.
unfoldFamPi ::
    foreach (n :: Nat) (tape :: List DagSlot) (a :: DagFam) (b :: DagFam) ->
    unfoldFam n tape (DFPi a b) :~: LFPi (unfoldFam n tape a) (unfoldFam n tape b)
unfoldFamPi _ [] _ _ = Refl
unfoldFamPi Zero (_ : _) _ _ = Refl
unfoldFamPi (Succ n) (MkDagSlot entry _ : rest) a b =
    unfoldFamPi n rest (substDRefFam n (entryToDagObj entry) a) (substDRefFam n (entryToDagObj entry) b)

-- | Unfolding distributes over 'DFApp'.
unfoldFamApp ::
    foreach (n :: Nat) (tape :: List DagSlot) (a :: DagFam) (m :: DagObj) ->
    unfoldFam n tape (DFApp a m) :~: LFApp (unfoldFam n tape a) (unfoldObj n tape m)
unfoldFamApp _ [] _ _ = Refl
unfoldFamApp Zero (_ : _) _ _ = Refl
unfoldFamApp (Succ n) (MkDagSlot entry _ : rest) a m =
    unfoldFamApp n rest (substDRefFam n (entryToDagObj entry) a) (substDRefObj n (entryToDagObj entry) m)

type UnfoldLookupRes :: Nat -> Nat -> List DagSlot -> LFDagEntry -> Type
data UnfoldLookupRes n i tape entry where
    MkUnfoldLookupRes ::
        DRefsBelow i (entryToDagObj entry) ->
        LEInc i n ->
        (unfoldObj n tape (DRef i) :~: unfoldObj n tape (entryToDagObj entry)) ->
        UnfoldLookupRes n i tape entry

unfoldLookupObjGo ::
    foreach (n :: Nat) (i :: Nat) (tape :: List DagSlot) (entry :: LFDagEntry) (fam :: DagFam) ->
    TapeAcyclic n tape ->
    lookupDag n i tape :~: Just (MkDagSlot entry fam) ->
    UnfoldLookupRes n i tape entry
unfoldLookupObjGo Zero _ _ _ _ TANil eq = case eq of {}
unfoldLookupObjGo (Succ n) i tape entry fam ta eq = case ta of
    TACons drb0 taRest -> case tape of
        s0 : rest -> case s0 of
            MkDagSlot e0 _ -> case reveal (eqNat i n) of
                Reveal True eqB -> case eqB of
                    Refl -> case eqNatSound i n eqB of
                        Refl -> case eq of
                            Refl ->
                                case substDRefAboveObjInc n n (entryToDagObj entry) (entryToDagObj entry) LEIncRefl drb0 of
                                    Refl -> MkUnfoldLookupRes drb0 (LEIncStep LEIncRefl) Refl
                Reveal False eqB -> case eqB of
                    Refl -> case unfoldLookupObjGo n i rest entry fam taRest eq of
                        MkUnfoldLookupRes drbI leIN eqRec ->
                            case substDRefAboveObjInc i n (entryToDagObj e0) (entryToDagObj entry) leIN drbI of
                                Refl -> MkUnfoldLookupRes drbI (LEIncStep leIN) eqRec

-- | Key acyclicity lemma: looking up node @i@ yields an entry with the exact same unfolding as @DRef i@ (single linear pass).
unfoldLookupObj ::
    foreach (n :: Nat) (i :: Nat) (tape :: List DagSlot) (entry :: LFDagEntry) (fam :: DagFam) ->
    TapeAcyclic n tape ->
    lookupDag n i tape :~: Just (MkDagSlot entry fam) ->
    unfoldObj n tape (DRef i) :~: unfoldObj n tape (entryToDagObj entry)
unfoldLookupObj n i tape entry fam ta eq = case unfoldLookupObjGo n i tape entry fam ta eq of
    MkUnfoldLookupRes _ _ eqRes -> eqRes

-- | Every 'entryToDagObj' has zero local 'DVar's, so shifting/substituting local vars leaves it unchanged.
noDVarEntry :: foreach (c :: Nat) (acc :: DagObj) (args :: List Nat) -> (shiftDagObj c acc :~: acc) -> shiftDagObj c (dagAppSpineAcc acc args) :~: dagAppSpineAcc acc args
noDVarEntry _ _ [] eq = eq
noDVarEntry c acc (i : is) eq = noDVarEntry c (DApp acc (DRef i)) is (case eq of Refl -> Refl)

substDVarEntry :: foreach (c :: Nat) (u :: DagObj) (acc :: DagObj) (args :: List Nat) -> (substDagObj c u acc :~: acc) -> substDagObj c u (dagAppSpineAcc acc args) :~: dagAppSpineAcc acc args
substDVarEntry _ _ _ [] eq = eq
substDVarEntry c u acc (i : is) eq = substDVarEntry c u (DApp acc (DRef i)) is (case eq of Refl -> Refl)

-- | 'substDRefObj' commutes with 'shiftDagObj' when the replacement is an entry (no 'DVar's).
substDRefShiftObj ::
    foreach (c :: Nat) (target :: Nat) (entry :: LFDagEntry) (obj :: DagObj) ->
    substDRefObj target (entryToDagObj entry) (shiftDagObj c obj)
        :~: shiftDagObj c (substDRefObj target (entryToDagObj entry) obj)
substDRefShiftObj _ _ _ (DVar _) = Refl
substDRefShiftObj c target (DagApp k args) (DRef i) = case reveal (eqNat i target) of
    Reveal True eq -> case eq of
        Refl -> case noDVarEntry c (DCon k) args Refl of Refl -> Refl
    Reveal False eq -> case eq of Refl -> Refl
substDRefShiftObj _ _ _ (DCon _) = Refl
substDRefShiftObj c target entry (DApp f a) =
    case substDRefShiftObj c target entry f of
        Refl -> case substDRefShiftObj c target entry a of Refl -> Refl

-- | 'substDRefObj' commutes with 'substDagObj' when the replacement is an entry (no 'DVar's).
substDRefSubstObj ::
    foreach (c :: Nat) (target :: Nat) (entry :: LFDagEntry) (u :: DagObj) (obj :: DagObj) ->
    substDRefObj target (entryToDagObj entry) (substDagObj c u obj)
        :~: substDagObj c (substDRefObj target (entryToDagObj entry) u) (substDRefObj target (entryToDagObj entry) obj)
substDRefSubstObj c target entry u (DVar x) = case thick c x of
    Nothing -> Refl
    Just _ -> Refl
substDRefSubstObj c target (DagApp k args) u (DRef i) = case reveal (eqNat i target) of
    Reveal True eq -> case eq of
        Refl -> case substDVarEntry c (substDRefObj target (dagAppSpineAcc (DCon k) args) u) (DCon k) args Refl of
            Refl -> Refl
    Reveal False eq -> case eq of Refl -> Refl
substDRefSubstObj _ _ _ _ (DCon _) = Refl
substDRefSubstObj c target entry u (DApp f a) =
    case substDRefSubstObj c target entry u f of
        Refl -> case substDRefSubstObj c target entry u a of Refl -> Refl

-- | 'substDRefFam' commutes with 'substDagFam' when the replacement is an entry.
substDRefSubstFam ::
    foreach (c :: Nat) (target :: Nat) (entry :: LFDagEntry) (u :: DagObj) (fam :: DagFam) ->
    substDRefFam target (entryToDagObj entry) (substDagFam c u fam)
        :~: substDagFam c (substDRefObj target (entryToDagObj entry) u) (substDRefFam target (entryToDagObj entry) fam)
substDRefSubstFam _ _ _ _ (DFCon _) = Refl
substDRefSubstFam c target entry u (DFPi a b) =
    case substDRefSubstFam c target entry u a of
        Refl -> case substDRefSubstFam (Succ c) target entry (shiftDagObj Zero u) b of
            Refl -> case substDRefShiftObj Zero target entry u of Refl -> Refl
substDRefSubstFam c target entry u (DFApp a m) =
    case substDRefSubstFam c target entry u a of
        Refl -> case substDRefSubstObj c target entry u m of Refl -> Refl

-- | 'dagObjToLF' commutes with 'shiftDagObj' on reference-free objects.
dagObjToLFShift ::
    foreach (c :: Nat) (u :: DagObj) ->
    DRefsBelow Zero u ->
    dagObjToLF (shiftDagObj c u) :~: shiftObj c (dagObjToLF u)
dagObjToLFShift _ (DVar _) DRBVar = Refl
dagObjToLFShift _ (DRef _) (DRBRef lt) = case lt of {}
dagObjToLFShift _ (DCon _) DRBCon = Refl
dagObjToLFShift c (DApp f a) (DRBApp df da) =
    case dagObjToLFShift c f df of
        Refl -> case dagObjToLFShift c a da of Refl -> Refl

-- | 'dagObjToLF' commutes with 'substDagObj' on reference-free terms.
dagObjToLFSubst ::
    foreach (c :: Nat) (u :: DagObj) (obj :: DagObj) ->
    DRefsBelow Zero obj ->
    dagObjToLF (substDagObj c u obj) :~: substObj c (dagObjToLF u) (dagObjToLF obj)
dagObjToLFSubst c u (DVar x) DRBVar = case thick c x of
    Nothing -> Refl
    Just _ -> Refl
dagObjToLFSubst _ _ (DRef _) (DRBRef lt) = case lt of {}
dagObjToLFSubst _ _ (DCon _) DRBCon = Refl
dagObjToLFSubst c u (DApp f a) (DRBApp df da) =
    case dagObjToLFSubst c u f df of
        Refl -> case dagObjToLFSubst c u a da of Refl -> Refl

-- | 'dagFamToLF' commutes with 'substDagFam' on reference-free terms.
dagFamToLFSubst ::
    foreach (c :: Nat) (u :: DagObj) (fam :: DagFam) ->
    DRefsBelow Zero u ->
    FamRefsBelow Zero fam ->
    dagFamToLF (substDagFam c u fam) :~: substFam c (dagObjToLF u) (dagFamToLF fam)
dagFamToLFSubst _ _ (DFCon _) _ FRBCon = Refl
dagFamToLFSubst c u (DFPi a b) dru (FRBPi da db) =
    case dagFamToLFSubst c u a dru da of
        Refl -> case dagObjToLFShift Zero u dru of
            Refl -> case dagFamToLFSubst (Succ c) (shiftDagObj Zero u) b (shiftDRB Zero u dru) db of
                Refl -> Refl
dagFamToLFSubst c u (DFApp a m) dru (FRBApp da dm) =
    case dagFamToLFSubst c u a dru da of
        Refl -> case dagObjToLFSubst c u m dm of Refl -> Refl

shiftDRB :: foreach (c :: Nat) (u :: DagObj) -> DRefsBelow n u -> DRefsBelow n (shiftDagObj c u)
shiftDRB _ (DVar _) DRBVar = DRBVar
shiftDRB _ (DRef _) (DRBRef lt) = DRBRef lt
shiftDRB _ (DCon _) DRBCon = DRBCon
shiftDRB c (DApp f a) (DRBApp df da) = DRBApp (shiftDRB c f df) (shiftDRB c a da)

substDRefBelowObj ::
    foreach (n :: Nat) (rep :: DagObj) (obj :: DagObj) ->
    DRefsBelow n rep ->
    DRefsBelow (Succ n) obj ->
    DRefsBelow n (substDRefObj n rep obj)
substDRefBelowObj _ _ (DVar _) _ DRBVar = DRBVar
substDRefBelowObj n rep (DRef i) drbRep (DRBRef lt) = case reveal (eqNat i n) of
    Reveal True eq -> case eq of Refl -> drbRep
    Reveal False eq -> case eq of Refl -> DRBRef (ltNotEq i n lt eq)
substDRefBelowObj _ _ (DCon _) _ DRBCon = DRBCon
substDRefBelowObj n rep (DApp f a) drbRep (DRBApp df da) =
    DRBApp (substDRefBelowObj n rep f drbRep df) (substDRefBelowObj n rep a drbRep da)

substDRefBelowFam ::
    foreach (n :: Nat) (rep :: DagObj) (fam :: DagFam) ->
    DRefsBelow n rep ->
    FamRefsBelow (Succ n) fam ->
    FamRefsBelow n (substDRefFam n rep fam)
substDRefBelowFam _ _ (DFCon _) _ FRBCon = FRBCon
substDRefBelowFam n rep (DFPi a b) drbRep (FRBPi da db) =
    FRBPi (substDRefBelowFam n rep a drbRep da) (substDRefBelowFam n rep b drbRep db)
substDRefBelowFam n rep (DFApp a m) drbRep (FRBApp da dm) =
    FRBApp (substDRefBelowFam n rep a drbRep da) (substDRefBelowObj n rep m drbRep dm)

ltNotEq :: foreach (i :: Nat) (n :: Nat) -> LTNat i (Succ n) -> eqNat i n :~: False -> LTNat i n
ltNotEq Zero Zero _ eq = case eq of {}
ltNotEq Zero (Succ _) _ _ = LESucc LEZero
ltNotEq (Succ _) Zero (LESucc lt) _ = case lt of {}
ltNotEq (Succ i) (Succ n) (LESucc lt) eq = LESucc (ltNotEq i n lt eq)

-- | Unfolding commutes with 'substDagObj'.
unfoldSubstDagObj ::
    foreach (n :: Nat) (tape :: List DagSlot) (c :: Nat) (u :: DagObj) (obj :: DagObj) ->
    TapeAcyclic n tape ->
    DRefsBelow n obj ->
    unfoldObj n tape (substDagObj c u obj) :~: substObj c (unfoldObj n tape u) (unfoldObj n tape obj)
unfoldSubstDagObj Zero [] c u obj TANil drb = dagObjToLFSubst c u obj drb
unfoldSubstDagObj (Succ n) (MkDagSlot entry _ : rest) c u obj (TACons drbE taRest) drb =
    case substDRefSubstObj c n entry u obj of
        Refl ->
            unfoldSubstDagObj
                n
                rest
                c
                (substDRefObj n (entryToDagObj entry) u)
                (substDRefObj n (entryToDagObj entry) obj)
                taRest
                (substDRefBelowObj n (entryToDagObj entry) obj drbE drb)

-- | Unfolding commutes with 'substDagFam'.
unfoldSubstDagFam ::
    foreach (n :: Nat) (tape :: List DagSlot) (c :: Nat) (u :: DagObj) (fam :: DagFam) ->
    TapeAcyclic n tape ->
    DRefsBelow n u ->
    FamRefsBelow n fam ->
    unfoldFam n tape (substDagFam c u fam) :~: substFam c (unfoldObj n tape u) (unfoldFam n tape fam)
unfoldSubstDagFam Zero [] c u fam TANil dru frb = dagFamToLFSubst c u fam dru frb
unfoldSubstDagFam (Succ n) (MkDagSlot entry _ : rest) c u fam (TACons drbE taRest) dru frb =
    case substDRefSubstFam c n entry u fam of
        Refl ->
            unfoldSubstDagFam
                n
                rest
                c
                (substDRefObj n (entryToDagObj entry) u)
                (substDRefFam n (entryToDagObj entry) fam)
                taRest
                (substDRefBelowObj n (entryToDagObj entry) u drbE dru)
                (substDRefBelowFam n (entryToDagObj entry) fam drbE frb)

-- | Proof witness that every pending 'EqTask' holds under specification unfolding.
type AllUnfoldEq :: Nat -> List DagSlot -> List EqTask -> Type
data AllUnfoldEq n tape ts where
    AUENil :: AllUnfoldEq n tape []
    AUEObj :: unfoldObj n tape o1 :~: unfoldObj n tape o2 -> AllUnfoldEq n tape rest -> AllUnfoldEq n tape (EqObj o1 o2 : rest)
    AUEFam :: unfoldFam n tape f1 :~: unfoldFam n tape f2 -> AllUnfoldEq n tape rest -> AllUnfoldEq n tape (EqFam f1 f2 : rest)

-- | Single-pass linear soundness of the worklist equality checker 'eqDagTasks'.
eqDagTasksSound ::
    foreach (fuel :: Nat) (n :: Nat) (tape :: List DagSlot) (ts :: List EqTask) ->
    TapeAcyclic n tape ->
    eqDagTasks fuel n tape ts :~: True ->
    AllUnfoldEq n tape ts
eqDagTasksSound _ _ _ [] _ _ = AUENil
eqDagTasksSound Zero _ _ (_ : _) _ eq = case eq of {}
eqDagTasksSound (Succ fuel) n tape (EqObj (DVar x) (DVar y) : rest) ta eq = case reveal (eqNat x y) of
    Reveal False eqB -> case eqB of Refl -> case eq of {}
    Reveal True eqB -> case eqB of
        Refl -> case eqNatSound x y eqB of
            Refl -> AUEObj Refl (eqDagTasksSound fuel n tape rest ta eq)
eqDagTasksSound (Succ fuel) n tape (EqObj (DCon x) (DCon y) : rest) ta eq = case reveal (eqNat x y) of
    Reveal False eqB -> case eqB of Refl -> case eq of {}
    Reveal True eqB -> case eqB of
        Refl -> case eqNatSound x y eqB of
            Refl -> AUEObj Refl (eqDagTasksSound fuel n tape rest ta eq)
eqDagTasksSound (Succ fuel) n tape (EqObj (DRef i) (DRef j) : rest) ta eq = case reveal (eqNat i j) of
    Reveal True eqB -> case eqB of
        Refl -> case eqNatSound i j eqB of
            Refl -> AUEObj Refl (eqDagTasksSound fuel n tape rest ta eq)
    Reveal False eqB -> case eqB of
        Refl -> case reveal (lookupDag n i tape) of
            Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
            Reveal (Just (MkDagSlot entry fam)) eqL -> case eqL of
                Refl -> case eqDagTasksSound fuel n tape (EqObj (entryToDagObj entry) (DRef j) : rest) ta eq of
                    AUEObj eqHead restEq -> case unfoldLookupObj n i tape entry fam ta eqL of
                        Refl -> AUEObj eqHead restEq
eqDagTasksSound (Succ fuel) n tape (EqObj (DRef i) (DCon c) : rest) ta eq = case reveal (lookupDag n i tape) of
    Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
    Reveal (Just (MkDagSlot entry fam)) eqL -> case eqL of
        Refl -> case eqDagTasksSound fuel n tape (EqObj (entryToDagObj entry) (DCon c) : rest) ta eq of
            AUEObj eqHead restEq -> case unfoldLookupObj n i tape entry fam ta eqL of
                Refl -> AUEObj eqHead restEq
eqDagTasksSound (Succ fuel) n tape (EqObj (DRef i) (DApp f a) : rest) ta eq = case reveal (lookupDag n i tape) of
    Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
    Reveal (Just (MkDagSlot entry fam)) eqL -> case eqL of
        Refl -> case eqDagTasksSound fuel n tape (EqObj (entryToDagObj entry) (DApp f a) : rest) ta eq of
            AUEObj eqHead restEq -> case unfoldLookupObj n i tape entry fam ta eqL of
                Refl -> AUEObj eqHead restEq
eqDagTasksSound (Succ _) _ _ (EqObj (DRef _) (DVar _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ fuel) n tape (EqObj (DCon c) (DRef j) : rest) ta eq = case reveal (lookupDag n j tape) of
    Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
    Reveal (Just (MkDagSlot entry fam)) eqL -> case eqL of
        Refl -> case eqDagTasksSound fuel n tape (EqObj (DCon c) (entryToDagObj entry) : rest) ta eq of
            AUEObj eqHead restEq -> case unfoldLookupObj n j tape entry fam ta eqL of
                Refl -> AUEObj eqHead restEq
eqDagTasksSound (Succ fuel) n tape (EqObj (DApp f a) (DRef j) : rest) ta eq = case reveal (lookupDag n j tape) of
    Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
    Reveal (Just (MkDagSlot entry fam)) eqL -> case eqL of
        Refl -> case eqDagTasksSound fuel n tape (EqObj (DApp f a) (entryToDagObj entry) : rest) ta eq of
            AUEObj eqHead restEq -> case unfoldLookupObj n j tape entry fam ta eqL of
                Refl -> AUEObj eqHead restEq
eqDagTasksSound (Succ _) _ _ (EqObj (DVar _) (DRef _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ fuel) n tape (EqObj (DApp f1 a1) (DApp f2 a2) : rest) ta eq =
    case eqDagTasksSound fuel n tape (EqObj f1 f2 : EqObj a1 a2 : rest) ta eq of
        AUEObj eqF (AUEObj eqA restEq) ->
            case unfoldObjApp n tape f1 a1 of
                Refl -> case unfoldObjApp n tape f2 a2 of
                    Refl -> case eqF of
                        Refl -> case eqA of
                            Refl -> AUEObj Refl restEq
eqDagTasksSound (Succ _) _ _ (EqObj (DVar _) (DCon _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ _) _ _ (EqObj (DVar _) (DApp _ _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ _) _ _ (EqObj (DCon _) (DVar _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ _) _ _ (EqObj (DCon _) (DApp _ _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ _) _ _ (EqObj (DApp _ _) (DVar _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ _) _ _ (EqObj (DApp _ _) (DCon _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ fuel) n tape (EqFam (DFCon x) (DFCon y) : rest) ta eq = case reveal (eqNat x y) of
    Reveal False eqB -> case eqB of Refl -> case eq of {}
    Reveal True eqB -> case eqB of
        Refl -> case eqNatSound x y eqB of
            Refl -> AUEFam Refl (eqDagTasksSound fuel n tape rest ta eq)
eqDagTasksSound (Succ fuel) n tape (EqFam (DFPi a1 b1) (DFPi a2 b2) : rest) ta eq =
    case eqDagTasksSound fuel n tape (EqFam a1 a2 : EqFam b1 b2 : rest) ta eq of
        AUEFam eqA (AUEFam eqB restEq) ->
            case unfoldFamPi n tape a1 b1 of
                Refl -> case unfoldFamPi n tape a2 b2 of
                    Refl -> case eqA of
                        Refl -> case eqB of
                            Refl -> AUEFam Refl restEq
eqDagTasksSound (Succ fuel) n tape (EqFam (DFApp a1 m1) (DFApp a2 m2) : rest) ta eq =
    case eqDagTasksSound fuel n tape (EqFam a1 a2 : EqObj m1 m2 : rest) ta eq of
        AUEFam eqA (AUEObj eqM restEq) ->
            case unfoldFamApp n tape a1 m1 of
                Refl -> case unfoldFamApp n tape a2 m2 of
                    Refl -> case eqA of
                        Refl -> case eqM of
                            Refl -> AUEFam Refl restEq
eqDagTasksSound (Succ _) _ _ (EqFam (DFCon _) (DFPi _ _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ _) _ _ (EqFam (DFCon _) (DFApp _ _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ _) _ _ (EqFam (DFPi _ _) (DFCon _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ _) _ _ (EqFam (DFPi _ _) (DFApp _ _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ _) _ _ (EqFam (DFApp _ _) (DFCon _) : _) _ eq = case eq of {}
eqDagTasksSound (Succ _) _ _ (EqFam (DFApp _ _) (DFPi _ _) : _) _ eq = case eq of {}

-- | Soundness of DAG-aware 'eqDagObj' against specification unfolding 'unfoldObj'.
eqDagObjSound ::
    foreach (fuel :: Nat) (n :: Nat) (tape :: List DagSlot) (o1 :: DagObj) (o2 :: DagObj) ->
    TapeAcyclic n tape ->
    eqDagObj fuel n tape o1 o2 :~: True ->
    unfoldObj n tape o1 :~: unfoldObj n tape o2
eqDagObjSound fuel n tape o1 o2 ta eq =
    case eqDagTasksSound fuel n tape [EqObj o1 o2] ta eq of
        AUEObj eqO AUENil -> eqO

-- | Soundness of DAG-aware 'eqDagFam' against specification unfolding 'unfoldFam'.
eqDagFamSound ::
    foreach (fuel :: Nat) (n :: Nat) (tape :: List DagSlot) (f1 :: DagFam) (f2 :: DagFam) ->
    TapeAcyclic n tape ->
    eqDagFam fuel n tape f1 f2 :~: True ->
    unfoldFam n tape f1 :~: unfoldFam n tape f2
eqDagFamSound fuel n tape f1 f2 ta eq =
    case eqDagTasksSound fuel n tape [EqFam f1 f2] ta eq of
        AUEFam eqF AUENil -> eqF

--------------------------------------------------------------------------------
-- Part 2: Verified DAG tape and soundness into declarative Edinburgh LF
--------------------------------------------------------------------------------

-- | Invariant on a verified prefix tape: every entry unfolds to a valid declarative 'HasLFType'.
type ValidDagTape :: LFSig -> Nat -> List DagSlot -> Type
data ValidDagTape sig n tape where
    VDTNil :: ValidDagTape sig Zero []
    VDTCons ::
        DRefsBelow n (entryToDagObj entry) ->
        FamRefsBelow n fam ->
        HasLFType sig [] (unfoldObj n rest (entryToDagObj entry)) (unfoldFam n rest fam) ->
        ValidDagTape sig n rest ->
        ValidDagTape sig (Succ n) (MkDagSlot entry fam : rest)

-- | Extract 'TapeAcyclic' from a 'ValidDagTape'.
validTapeAcyclic :: ValidDagTape sig n tape -> TapeAcyclic n tape
validTapeAcyclic VDTNil = TANil
validTapeAcyclic (VDTCons drb _ _ rest) = TACons drb (validTapeAcyclic rest)

-- | Looking up a node in 'ValidDagTape' yields its declarative 'HasLFType' and 'FamRefsBelow'.
lookupValidDag ::
    foreach (sig :: LFSig) (n :: Nat) (i :: Nat) (tape :: List DagSlot) (entry :: LFDagEntry) (fam :: DagFam) ->
    ValidDagTape sig n tape ->
    lookupDag n i tape :~: Just (MkDagSlot entry fam) ->
    Tuple2
        (FamRefsBelow n fam)
        (HasLFType sig [] (unfoldObj n tape (DRef i)) (unfoldFam n tape fam))
lookupValidDag _ _ _ [] _ _ VDTNil eq = case eq of {}
lookupValidDag sig (Succ n) i (MkDagSlot e0 f0 : rest) entry fam (VDTCons drb0 frb0 ht0 vtRest) eq =
    case reveal (eqNat i n) of
        Reveal True eqB -> case eqB of
            Refl -> case eq of
                Refl -> case substDRefAboveFam n n (entryToDagObj entry) fam (leRefl n) frb0 of
                    Refl -> (weakenFRB (leSuccR (leRefl n)) frb0, ht0)
        Reveal False eqB -> case eqB of
            Refl -> case lookupValidDag sig n i rest entry fam vtRest eq of
                (frbI, htI) -> case substDRefAboveFam n n (entryToDagObj e0) fam (leRefl n) frbI of
                    Refl -> (weakenFRB (leSuccR (leRefl n)) frbI, htI)

-- | Result of checking an argument spine against a head 'DagObj' and Pi telescope.
type CheckedSpineRes :: LFSig -> Nat -> List DagSlot -> DagObj -> DagFam -> Type
data CheckedSpineRes sig n tape spine outFam where
    MkCheckedSpineRes ::
        DRefsBelow n spine ->
        FamRefsBelow n outFam ->
        HasLFType sig [] (unfoldObj n tape spine) (unfoldFam n tape outFam) ->
        CheckedSpineRes sig n tape spine outFam

substDRBFam ::
    foreach (c :: Nat) (u :: DagObj) (fam :: DagFam) ->
    DRefsBelow n u ->
    FamRefsBelow n fam ->
    FamRefsBelow n (substDagFam c u fam)
substDRBFam _ _ (DFCon _) _ FRBCon = FRBCon
substDRBFam c u (DFPi a b) dru (FRBPi da db) =
    FRBPi (substDRBFam c u a dru da) (substDRBFam (Succ c) (shiftDagObj Zero u) b (shiftDRB Zero u dru) db)
substDRBFam c u (DFApp a m) dru (FRBApp da dm) =
    FRBApp (substDRBFam c u a dru da) (substDRBObj c u m dru dm)

substDRBObj ::
    foreach (c :: Nat) (u :: DagObj) (obj :: DagObj) ->
    DRefsBelow n u ->
    DRefsBelow n obj ->
    DRefsBelow n (substDagObj c u obj)
substDRBObj c u (DVar x) dru DRBVar = case thick c x of
    Nothing -> dru
    Just _ -> DRBVar
substDRBObj _ _ (DRef _) _ (DRBRef lt) = DRBRef lt
substDRBObj _ _ (DCon _) _ DRBCon = DRBCon
substDRBObj c u (DApp f a) dru (DRBApp df da) =
    DRBApp (substDRBObj c u f dru df) (substDRBObj c u a dru da)

-- | Soundness of checking an argument index spine @[i_1, ..., i_m]@ ('checkDagArgs').
checkDagArgsSound ::
    foreach (sig :: LFSig) (n :: Nat) (tape :: List DagSlot) (headObj :: DagObj) (fam :: DagFam) (args :: List Nat) (outFam :: DagFam) ->
    ValidDagTape sig n tape ->
    DRefsBelow n headObj ->
    FamRefsBelow n fam ->
    HasLFType sig [] (unfoldObj n tape headObj) (unfoldFam n tape fam) ->
    checkDagArgs n tape fam args :~: Just outFam ->
    CheckedSpineRes sig n tape (dagAppSpineAcc headObj args) outFam
checkDagArgsSound _ _ _ _ _ [] _ _ drb frb ht Refl = MkCheckedSpineRes drb frb ht
checkDagArgsSound _ _ _ _ (DFCon _) (_ : _) _ _ _ _ _ eq = case eq of {}
checkDagArgsSound _ _ _ _ (DFApp _ _) (_ : _) _ _ _ _ _ eq = case eq of {}
checkDagArgsSound sig n tape headObj (DFPi dom cod) (i : rest) outFam vt drb (FRBPi _ frbCod) ht eq =
    case reveal (lookupDag n i tape) of
        Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
        Reveal (Just slot) eqL -> case eqL of
            Refl -> case slot of
                MkDagSlot eI tyI ->
                    checkDagArgsEqSound
                        sig
                        n
                        tape
                        headObj
                        dom
                        cod
                        i
                        rest
                        outFam
                        eI
                        tyI
                        (eqDagFam (eqDagFuel n tyI dom) n tape tyI dom)
                        vt
                        drb
                        frbCod
                        ht
                        eqL
                        Refl
                        eq

checkDagArgsEqSound ::
    foreach (sig :: LFSig) (n :: Nat) (tape :: List DagSlot) (headObj :: DagObj) (dom :: DagFam) (cod :: DagFam) (i :: Nat) (rest :: List Nat) (outFam :: DagFam) (eI :: LFDagEntry) (tyI :: DagFam) (ok :: Bool) ->
    ValidDagTape sig n tape ->
    DRefsBelow n headObj ->
    FamRefsBelow n cod ->
    HasLFType sig [] (unfoldObj n tape headObj) (unfoldFam n tape (DFPi dom cod)) ->
    lookupDag n i tape :~: Just (MkDagSlot eI tyI) ->
    eqDagFam (eqDagFuel n tyI dom) n tape tyI dom :~: ok ->
    checkDagArgsCheck n tape cod i rest ok :~: Just outFam ->
    CheckedSpineRes sig n tape (dagAppSpineAcc headObj (i : rest)) outFam
checkDagArgsEqSound _ _ _ _ _ _ _ _ _ _ _ False _ _ _ _ _ _ eq = case eq of {}
checkDagArgsEqSound sig n tape headObj dom cod i rest outFam eI tyI True vt drb frbCod ht eqL eqEq eq =
    let ta = validTapeAcyclic vt
     in case lookupValidDag sig n i tape eI tyI vt eqL of
            (_, htI) -> case eqDagFamSound (eqDagFuel n tyI dom) n tape tyI dom ta eqEq of
                Refl ->
                    let ltI = lookupDagLT n i tape (MkDagSlot eI tyI) eqL
                        drbRef = DRBRef ltI
                        htApp :: HasLFType sig [] (unfoldObj n tape (DApp headObj (DRef i))) (unfoldFam n tape (substDagFam Zero (DRef i) cod))
                        htApp =
                            case unfoldObjApp n tape headObj (DRef i) of
                                Refl -> case unfoldFamPi n tape dom cod of
                                    Refl -> case unfoldSubstDagFam n tape Zero (DRef i) cod ta drbRef frbCod of
                                        Refl -> LFTApp ht htI
                     in checkDagArgsSound
                            sig
                            n
                            tape
                            (DApp headObj (DRef i))
                            (substDagFam Zero (DRef i) cod)
                            rest
                            outFam
                            vt
                            (DRBApp drb drbRef)
                            (substDRBFam Zero (DRef i) cod drbRef frbCod)
                            htApp
                            eq

-- | Soundness of checking one 'LFDagEntry' ('checkDagEntry').
checkDagEntrySound ::
    foreach (sig :: LFSig) (n :: Nat) (tape :: List DagSlot) (entry :: LFDagEntry) (outFam :: DagFam) ->
    ValidDagTape sig n tape ->
    checkDagEntry sig n tape entry :~: Just outFam ->
    CheckedSpineRes sig n tape (entryToDagObj entry) outFam
checkDagEntrySound sig@(MkLFSig _ ods _) n tape (DagApp c args) outFam vt eq =
    case reveal (lookupFam c ods) of
        Reveal Nothing eqF -> case eqF of Refl -> case eq of {}
        Reveal (Just fam) eqF -> case eqF of
            Refl -> case reveal (liftFam fam) of
                Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
                Reveal (Just dfam) eqL -> case eqL of
                    Refl -> case liftFamZeroRefs fam dfam eqL of
                        (frb0, _) ->
                            let htCon :: HasLFType sig [] (unfoldObj n tape (DCon c)) (unfoldFam n tape dfam)
                                htCon =
                                    case unfoldObjCon n tape c of
                                        Refl -> case unfoldLiftFam n tape fam dfam eqL of
                                            Refl -> LFTCon (lookupFamSound c ods fam eqF)
                             in checkDagArgsSound
                                    sig
                                    n
                                    tape
                                    (DCon c)
                                    dfam
                                    args
                                    outFam
                                    vt
                                    DRBCon
                                    (weakenFRB LEZero frb0)
                                    htCon
                                    eq

-- | Equality of 'unfoldObj' across two tapes with the exact same entry list (ignoring 'DagFam' fields).
type SameEntries :: List DagSlot -> List DagSlot -> Type
data SameEntries t1 t2 where
    SENil :: SameEntries [] []
    SECons :: SameEntries r1 r2 -> SameEntries (MkDagSlot e f1 : r1) (MkDagSlot e f2 : r2)

unfoldObjSameEntries ::
    foreach (n :: Nat) (t1 :: List DagSlot) (t2 :: List DagSlot) (obj :: DagObj) ->
    SameEntries t1 t2 ->
    unfoldObj n t1 obj :~: unfoldObj n t2 obj
unfoldObjSameEntries Zero t1 t2 _ se = case se of
    SENil -> Refl
    SECons _ -> Refl
unfoldObjSameEntries (Succ n) t1 t2 obj se = case se of
    SENil -> Refl
    SECons seRest -> case t1 of
        s1 : r1 -> case s1 of
            MkDagSlot e _ -> case t2 of
                s2 : r2 -> case s2 of
                    MkDagSlot _ _ -> unfoldObjSameEntries n r1 r2 (substDRefObj n (entryToDagObj e) obj) seRest

-- | Soundness of verifying all steps of an 'LFDag' ('checkLFDagSteps').
checkLFDagStepsSound ::
    foreach (sig :: LFSig) (n :: Nat) (tape :: List DagSlot) (dag :: LFDag) (nFinal :: Nat) (tapeFinal :: List DagSlot) ->
    ValidDagTape sig n tape ->
    checkLFDagSteps sig n tape dag :~: Just (nFinal, tapeFinal) ->
    ValidDagTape sig nFinal tapeFinal
checkLFDagStepsSound _ _ _ [] _ _ vt eq = case eq of Refl -> vt
checkLFDagStepsSound sig n tape (entry : rest) nFinal tapeFinal vt eq =
    case reveal (checkDagEntry sig n tape entry) of
        Reveal Nothing eqE -> case eqE of Refl -> case eq of {}
        Reveal (Just fam) eqE -> case eqE of
            Refl -> case checkDagEntrySound sig n tape entry fam vt eqE of
                MkCheckedSpineRes drb frb ht ->
                    checkLFDagStepsSound sig (Succ n) (MkDagSlot entry fam : tape) rest nFinal tapeFinal (VDTCons drb frb ht vt) eq

-- | Relate 'unfoldDagGo' to the final tape produced by 'checkLFDagSteps'.
unfoldDagGoMatch ::
    foreach (sig :: LFSig) (n :: Nat) (t1 :: List DagSlot) (t2 :: List DagSlot) (dag :: LFDag) (nFinal :: Nat) (eLast :: LFDagEntry) (fLast :: DagFam) (restFinal :: List DagSlot) ->
    SameEntries t1 t2 ->
    checkLFDagSteps sig n t1 dag :~: Just (Succ nFinal, MkDagSlot eLast fLast : restFinal) ->
    unfoldDagGo n t2 dag :~: unfoldObj nFinal restFinal (entryToDagObj eLast)
unfoldDagGoMatch _ n t1 t2 [] nFinal eLast fLast restFinal se eq = case eq of
    Refl -> case se of
        SECons seRest -> case t1 of
            s1 : r1 -> case s1 of
                MkDagSlot e1 _ -> case t2 of
                    s2 : r2 -> case s2 of
                        MkDagSlot _ _ -> case eqNatRefl nFinal of
                            Refl -> unfoldObjSameEntries nFinal r2 r1 (entryToDagObj e1) (symSE seRest)
unfoldDagGoMatch sig n t1 t2 (entry : rest) nFinal eLast fLast restFinal se eq =
    case reveal (checkDagEntry sig n t1 entry) of
        Reveal Nothing eqE -> case eqE of Refl -> case eq of {}
        Reveal (Just fam) eqE -> case eqE of
            Refl -> unfoldDagGoMatch sig (Succ n) (MkDagSlot entry fam : t1) (MkDagSlot entry (DFCon Zero) : t2) rest nFinal eLast fLast restFinal (SECons se) eq

symSE :: SameEntries t1 t2 -> SameEntries t2 t1
symSE SENil = SENil
symSE (SECons se) = SECons (symSE se)

{- | Generic soundness bridge: every flat 'LFDag' accepted by the ~80-line
logic-agnostic checker 'checkLFDag' unfolds to a declarative 'HasLFType'
derivation in "DHCore.Dep.Hilbert.LF" for ANY 'LFSig'.
-}
checkLFDagToLF ::
    foreach (sig :: LFSig) (dag :: LFDag) (target :: LFFam) ->
    checkLFDag sig dag target :~: True ->
    HasLFType sig [] (unfoldDag dag) target
checkLFDagToLF sig dag target eq = case reveal (checkLFDagSteps sig Zero [] dag) of
    Reveal Nothing eqS -> case eqS of Refl -> case eq of {}
    Reveal (Just (_, [])) eqS -> case eqS of Refl -> case eq of {}
    Reveal (Just (Zero, s0 : rs0)) eqS -> case eqS of
        Refl -> case checkLFDagStepsSound sig Zero [] dag Zero (s0 : rs0) VDTNil eqS of {}
    Reveal (Just (Succ m, MkDagSlot eLast got : rest)) eqS -> case eqS of
        Refl -> case checkLFDagStepsSound sig Zero [] dag (Succ m) (MkDagSlot eLast got : rest) VDTNil eqS of
            vt@(VDTCons _ frb htLast _) -> case reveal (liftFam target) of
                Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
                Reveal (Just expFam) eqL -> case eqL of
                    Refl ->
                        let fuel = eqDagFuel (Succ m) got expFam
                            ta = validTapeAcyclic vt
                         in case eqDagFamSound fuel (Succ m) (MkDagSlot eLast got : rest) got expFam ta eq of
                                eqUnf ->
                                    case unfoldLiftFam (Succ m) (MkDagSlot eLast got : rest) target expFam eqL of
                                        Refl ->
                                            case substDRefAboveFam m m (entryToDagObj eLast) got (leRefl m) frb of
                                                Refl ->
                                                    case eqUnf of
                                                        Refl ->
                                                            case unfoldDagGoMatch sig Zero [] [] dag m eLast got rest SENil eqS of
                                                                Refl -> htLast

--------------------------------------------------------------------------------
-- Part 3: Compact bijective-base-2 prefix bit codec soundness and round-trip
--------------------------------------------------------------------------------

-- | Arithmetic specification of 'divMod2': @m == 2*q + (if b then 1 else 0)@.
divMod2Sound ::
    foreach (m :: Nat) ->
    case divMod2 m of
        (q, False) -> doubleNat q :~: m
        (q, True) -> Succ (doubleNat q) :~: m
divMod2Sound Zero = Refl
divMod2Sound (Succ Zero) = Refl
divMod2Sound (Succ (Succ m)) = case reveal (divMod2 m) of
    Reveal (q, False) eq -> case eq of
        Refl -> case divMod2Sound m of Refl -> Refl
    Reveal (q, True) eq -> case eq of
        Refl -> case divMod2Sound m of Refl -> Refl

-- | Quotient of 'divMod2' is always @<= m@.
divMod2LE ::
    foreach (m :: Nat) ->
    case divMod2 m of
        (q, _) -> LE q m
divMod2LE Zero = LEZero
divMod2LE (Succ Zero) = LEZero
divMod2LE (Succ (Succ m)) = case reveal (divMod2 m) of
    Reveal (q, _) eq -> case eq of
        Refl -> LESucc (leSuccR (divMod2LE m))

-- | Exact bit length of 'encodeBinNatAt'.
lenEncodeBinNatAt ::
    foreach (fuel :: Nat) (n :: Nat) (acc :: List Bit) ->
    lenBits (encodeBinNatAt fuel n acc) :~: plus (binNatBitLenAt fuel n) (lenBits acc)
lenEncodeBinNatAt Zero _ _ = Refl
lenEncodeBinNatAt (Succ _) Zero _ = Refl
lenEncodeBinNatAt (Succ fuel) (Succ m) acc = case reveal (divMod2 m) of
    Reveal (q, False) eq -> case eq of
        Refl -> case lenEncodeBinNatAt fuel q acc of Refl -> Refl
    Reveal (q, True) eq -> case eq of
        Refl -> case lenEncodeBinNatAt fuel q acc of Refl -> Refl

-- | Exact bit length of 'encodeNatListAcc'.
lenEncodeNatListAcc ::
    foreach (xs :: List Nat) (acc :: List Bit) ->
    lenBits (encodeNatListAcc xs acc) :~: plus (natListBitLen xs) (lenBits acc)
lenEncodeNatListAcc [] _ = Refl
lenEncodeNatListAcc (x : xs) acc =
    case lenEncodeBinNatAt x x (encodeNatListAcc xs acc) of
        Refl -> case lenEncodeNatListAcc xs acc of
            Refl -> case plusAssoc (binNatBitLen x) (natListBitLen xs) (lenBits acc) of Refl -> Refl

-- | Exact bit length of 'encodeDagEntryAcc'.
lenEncodeDagEntryAcc ::
    foreach (e :: LFDagEntry) (acc :: List Bit) ->
    lenBits (encodeDagEntryAcc e acc) :~: plus (dagEntryBitLen e) (lenBits acc)
lenEncodeDagEntryAcc (DagApp c args) acc =
    case lenEncodeBinNatAt c c (encodeNatListAcc args acc) of
        Refl -> case lenEncodeNatListAcc args acc of
            Refl -> case plusAssoc (binNatBitLen c) (natListBitLen args) (lenBits acc) of Refl -> Refl

-- | Exact bit length of 'encodeLFDagAcc'.
lenEncodeLFDagAcc ::
    foreach (dag :: LFDag) (acc :: List Bit) ->
    lenBits (encodeLFDagAcc dag acc) :~: plus (lfDagBitLen dag) (lenBits acc)
lenEncodeLFDagAcc [] _ = Refl
lenEncodeLFDagAcc (e : es) acc =
    case lenEncodeDagEntryAcc e (encodeLFDagAcc es acc) of
        Refl -> case lenEncodeLFDagAcc es acc of
            Refl -> case plusAssoc (dagEntryBitLen e) (lfDagBitLen es) (lenBits acc) of Refl -> Refl

-- | Exact bit length of 'encodeLFDagBits'.
lfDagBitLenExact :: foreach (dag :: LFDag) -> lenBits (encodeLFDagBits dag) :~: lfDagBitLen dag
lfDagBitLenExact dag = case lenEncodeLFDagAcc dag [] of
    Refl -> plusZeroR (lfDagBitLen dag)

leAddR :: foreach (a :: Nat) (b :: Nat) -> LE a (plus a b)
leAddR Zero _ = LEZero
leAddR (Succ a) b = LESucc (leAddR a b)

leAddL :: foreach (a :: Nat) (b :: Nat) -> LE b (plus a b)
leAddL Zero b = leRefl b
leAddL (Succ a) b = leSuccR (leAddL a b)

-- | Fuel-bounded prefix decoding of bijective-base-2 'Nat'.
decodeBinNatAtFuel ::
    foreach (encFuel :: Nat) (n :: Nat) (decFuel :: Nat) (rest :: List Bit) ->
    LE n encFuel ->
    LE (binNatBitLenAt encFuel n) decFuel ->
    decodeBinNatAt decFuel (encodeBinNatAt encFuel n rest) :~: Just (n, rest)
decodeBinNatAtFuel Zero Zero Zero _ _ leD = case leD of {}
decodeBinNatAtFuel Zero Zero (Succ _) _ _ _ = Refl
decodeBinNatAtFuel Zero (Succ _) _ _ leE _ = case leE of {}
decodeBinNatAtFuel (Succ _) Zero Zero _ _ leD = case leD of {}
decodeBinNatAtFuel (Succ _) Zero (Succ _) _ _ _ = Refl
decodeBinNatAtFuel (Succ _) (Succ _) Zero _ _ leD = case leD of {}
decodeBinNatAtFuel (Succ ef) (Succ m) (Succ df) rest (LESucc leE) (LESucc leD) =
    case reveal (divMod2 m) of
        Reveal (q, False) eq -> case eq of
            Refl ->
                let leQ = leTrans (divMod2LE m) leE
                    leDQ = leTrans (leSuccR (leRefl (binNatBitLenAt ef q))) leD
                 in case decodeBinNatAtFuel ef q df rest leQ leDQ of
                        Refl -> case divMod2Sound m of Refl -> Refl
        Reveal (q, True) eq -> case eq of
            Refl ->
                let leQ = leTrans (divMod2LE m) leE
                    leDQ = leTrans (leSuccR (leRefl (binNatBitLenAt ef q))) leD
                 in case decodeBinNatAtFuel ef q df rest leQ leDQ of
                        Refl -> case divMod2Sound m of Refl -> Refl

-- | Fuel-bounded prefix decoding of 'List Nat'.
decodeNatListAtFuel ::
    foreach (xs :: List Nat) (fuel :: Nat) (rest :: List Bit) ->
    LE (natListBitLen xs) fuel ->
    decodeNatListAt fuel (encodeNatListAcc xs rest) :~: Just (xs, rest)
decodeNatListAtFuel [] Zero _ le = case le of {}
decodeNatListAtFuel [] (Succ _) _ _ = Refl
decodeNatListAtFuel (_ : _) Zero _ le = case le of {}
decodeNatListAtFuel (x : xs) (Succ k) rest (LESucc le) =
    let leX = leTrans (leAddR (binNatBitLen x) (natListBitLen xs)) le
        leXs = leTrans (leAddL (binNatBitLen x) (natListBitLen xs)) le
     in case decodeBinNatAtFuel x x k (encodeNatListAcc xs rest) (leRefl x) leX of
            Refl -> case decodeNatListAtFuel xs k rest leXs of Refl -> Refl

-- | Fuel-bounded prefix decoding of 'LFDagEntry'.
decodeDagEntryAtFuel ::
    foreach (e :: LFDagEntry) (fuel :: Nat) (rest :: List Bit) ->
    LE (dagEntryBitLen e) fuel ->
    decodeDagEntryAt fuel (encodeDagEntryAcc e rest) :~: Just (e, rest)
decodeDagEntryAtFuel (DagApp c args) fuel rest le =
    let leC = leTrans (leAddR (binNatBitLen c) (natListBitLen args)) le
        leArgs = leTrans (leAddL (binNatBitLen c) (natListBitLen args)) le
     in case decodeBinNatAtFuel c c fuel (encodeNatListAcc args rest) (leRefl c) leC of
            Refl -> case decodeNatListAtFuel args fuel rest leArgs of Refl -> Refl

-- | Fuel-bounded prefix decoding of 'LFDag'.
decodeLFDagAtFuel ::
    foreach (dag :: LFDag) (fuel :: Nat) (rest :: List Bit) ->
    LE (lfDagBitLen dag) fuel ->
    decodeLFDagAt fuel (encodeLFDagAcc dag rest) :~: Just (dag, rest)
decodeLFDagAtFuel [] Zero _ le = case le of {}
decodeLFDagAtFuel [] (Succ _) _ _ = Refl
decodeLFDagAtFuel (_ : _) Zero _ le = case le of {}
decodeLFDagAtFuel (e : es) (Succ k) rest (LESucc le) =
    let leE = leTrans (leAddR (dagEntryBitLen e) (lfDagBitLen es)) le
        leEs = leTrans (leAddL (dagEntryBitLen e) (lfDagBitLen es)) le
     in case decodeDagEntryAtFuel e k (encodeLFDagAcc es rest) leE of
            Refl -> case decodeLFDagAtFuel es k rest leEs of Refl -> Refl

-- | Lossless prefix-free bit round-trip theorem for every flat 'LFDag' certificate.
lfDagBitsRoundTrip :: foreach (dag :: LFDag) -> decodeLFDagBits (encodeLFDagBits dag) :~: Just dag
lfDagBitsRoundTrip dag = case lfDagBitLenExact dag of
    Refl -> case decodeLFDagAtFuel dag (lfDagBitLen dag) [] (leRefl (lfDagBitLen dag)) of
        Refl -> Refl

--------------------------------------------------------------------------------
-- Part 4: Example flat DAG LF certificate in sigHilbertLF
--------------------------------------------------------------------------------

{- | Example flat DAG certificate in an extended 'sigHilbertLF' (with base
atom @p0 : o@) proving @pf (arr p0 p0)@ via @axI p0@ with DAG sharing.
-}
dagHilbertExample :: LFDag
dagHilbertExample =
    let n0 = Zero
        n1 = Succ n0
        n2 = Succ n1
        -- With extended sig where constant 8 is atom p0 : o:
        -- node 0: p0 : o
        -- node 1: axI p0 : pf (arr p0 p0)
        cAxI = n2
        cAtom = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
     in [ DagApp cAtom []
        , DagApp cAxI [n0]
        ]

-- | Target LF family @pf (arr p0 p0)@ for 'dagHilbertExample'.
dagHilbertExampleTy :: LFFam
dagHilbertExampleTy =
    let cAtom = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
        p0 = LOCon cAtom
     in LFApp (LFCon (Succ Zero)) (LOApp (LOApp (LOCon Zero) p0) p0)
