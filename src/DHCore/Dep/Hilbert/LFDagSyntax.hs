{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax, ~80-line logic-agnostic linear-time flat DAG
verifier ('checkLFDag'), and logarithmic bijective-base-2 prefix bit codec for
Edinburgh LF proof DAGs ("DHCore.Dep.Hilbert.LFDag").

This module imports ONLY "DHCore.Dep.Hilbert.LFSyntax" and basic arithmetic
primitives: it has ZERO imports of Dependent Core syntax, typing, or checking.
Every flat DAG entry applies an LF signature constant to earlier forward-indexed
node IDs, eliminating de Bruijn context shifting and enabling O(1) hash-consed
pointer equality ('eqDagObj') with 1-step definitional expansion on fixed-depth
rule schemas.

See Note [Flat DAG LF certificates and linear-time checking].
-}
module DHCore.Dep.Hilbert.LFDagSyntax (
    -- * Flat topologically ordered LF DAG syntax
    LFDagEntry (..),
    LFDag,
    DagObj (..),
    DagFam (..),
    DagSlot (..),

    -- * Lifting and unfolding between LF syntax and DAG syntax
    liftObjApp (..),
    liftObj (..),
    liftFamPi (..),
    liftFamApp (..),
    liftFam (..),
    dagAppSpineAcc (..),
    entryToDagObj (..),
    dagObjToLF (..),
    dagFamToLF (..),
    substDRefMatch (..),
    substDRefObj (..),
    substDRefFam (..),
    unfoldObj (..),
    unfoldFam (..),

    -- * De Bruijn substitution on DAG objects and families (DRef is immutable)
    shiftDagObj (..),
    substDagVar (..),
    substDagObj (..),
    substDagFam (..),

    -- * DAG tape lookup and O(1) hash-consed structural equality
    lookupDagAt (..),
    lookupDag (..),
    dagObjSize (..),
    dagFamSize (..),
    slotEntry (..),
    expandDagRef (..),
    EqTask (..),
    eqDagCont (..),
    eqDagExpandL (..),
    eqDagExpandR (..),
    eqDagRef (..),
    eqDagTasks (..),
    eqDagFuel (..),
    eqDagObj (..),
    eqDagFam (..),

    -- * Logic-agnostic flat DAG LF checker
    checkDagArgsCheck (..),
    checkDagArgsSlot (..),
    checkDagArgsLook (..),
    checkDagArgs (..),
    checkDagEntryLift (..),
    checkDagEntryLook (..),
    checkDagEntry (..),
    checkLFDagNext (..),
    checkLFDagSteps (..),
    checkLFDagTarget (..),
    checkLFDagHead (..),
    checkLFDagList (..),
    checkLFDagPair (..),
    checkLFDagRes (..),
    checkLFDag (..),
    unfoldDagEnd (..),
    unfoldDagGo (..),
    unfoldDag (..),

    -- * Compact bijective-base-2 prefix bit codec (O(log n) per node index)
    divMod2Step (..),
    divMod2 (..),
    binNatBitLenStep (..),
    binNatBitLenAt (..),
    binNatBitLen (..),
    encodeBinNatStep (..),
    encodeBinNatAt (..),
    encodeBinNatAcc (..),
    natListBitLen (..),
    encodeNatListAcc (..),
    dagEntryBitLen (..),
    encodeDagEntryAcc (..),
    lfDagBitLen (..),
    encodeLFDagAcc (..),
    encodeLFDagBits (..),
    doubleNat (..),
    decodeBinNatStep (..),
    decodeBinNatAt (..),
    decodeNatListCons2 (..),
    decodeNatListCons1 (..),
    decodeNatListAt (..),
    decodeDagEntry2 (..),
    decodeDagEntry1 (..),
    decodeDagEntryAt (..),
    decodeLFDagCons2 (..),
    decodeLFDagCons1 (..),
    decodeLFDagAt (..),
    decodeLFDagFinish (..),
    decodeLFDagBits (..),
) where

import DHCore.Dep.Hilbert.BetaSyntax (Bit (..), lenBits (..))
import DHCore.Dep.Hilbert.LFSyntax (
    LFFam (..),
    LFObj (..),
    LFSig (..),
    lookupFam (..),
    sigObjDecls (..),
 )
import DHCore.Dep.Hilbert.Syntax (andBool (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Flat DAG LF certificates and linear-time checking]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Tree-structured Edinburgh LF proof objects duplicate shared sub-types,
contexts, and sub-derivations exponentially on real Dependent Haskell modules.
A flat topologically ordered LF DAG ('LFDag') stores each shared syntax node
or sub-proof once at forward index @0, 1, ..., n - 1@:

  * Each 'LFDagEntry' (@DagApp c [i_1, ..., i_m]@) applies signature constant
    @LOCon c@ to earlier DAG node IDs @i_r < curLen@.
  * Forward indices ('DRef i') are immutable as the DAG grows, avoiding the
    @O(k^2)@ shifting cost of reverse de Bruijn contexts.
  * During checking, 'eqDagObj' tests @DRef i == DRef j@ in O(1) without
    unfolding shared sub-DAGs; only when comparing a 'DRef' against a fixed
    schema constructor in a rule type does it expand one step via 'lookupDag'.
  * The checker 'checkLFDag' is ~80 lines and 100% logic-agnostic (importing
    only "DHCore.Dep.Hilbert.LFSyntax"). Soundness into declarative LF
    ('checkLFDagToLF' in "DHCore.Dep.Hilbert.LFDag") and reflection into
    "DHCore.Dep.Typing" ('reflectLFDag' in "DHCore.Dep.Hilbert.LFReflect")
    keep the operational checking TCB minimal.

Wire serialization uses bijective base-2 coding (@0@ -> @0@, @2q+1@ ->
@10 ++ enc q@, @2q+2@ -> @11 ++ enc q@), encoding each DAG index @i@ in
@2 * floor(log2(i + 1)) + 1@ bits instead of @i + 1@ unary bits.
-}

{- Note [Flat DAG LF vs MM0]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Metamath Zero (Carneiro, CICM 2020) achieves linear-time checking and tiny
proof certificates via a flat indexed proof tape where each step references
earlier proved theorems by index. Flat DAG Edinburgh LF ('LFDag') adopts the
same indexed DAG tape directly on top of our existing dependent-type LF
calculus ("DHCore.Dep.Hilbert.LFSyntax") instead of introducing a second
separate logic and verifier for MM0:

  * Dependent Core judgments carry dependent type indices (contexts, types,
    terms, and coercions) that map naturally into LF dependent products
    ('LFPi') and family applications ('LFApp').
  * One ~80-line checker ('checkLFDag') checks both propositional Hilbert LF
    DAGs ('sigHilbertLF') and Dependent Core DAGs ('coreSig'), with a single
    soundness theorem ('checkLFDagToLF') and single reflection theorem
    ('reflectLFDag').
  * Existing "DHCore.Dep.Hilbert.Cert" remains intact for propositional
    Hilbert / Condensed Detachment certificates; a full MM0 backend for Core
    remains a possible future direction if external MM0 interoperability is
    needed.
-}

--------------------------------------------------------------------------------
-- Flat topologically ordered LF DAG syntax
--------------------------------------------------------------------------------

-- | One flat DAG node applying signature constant @c@ to earlier forward-indexed nodes.
data LFDagEntry
    = DagApp Nat (List Nat)
    deriving (Eq, Show)

-- | A flat topologically ordered Edinburgh LF proof DAG (node @0@ first, conclusion last).
type LFDag = List LFDagEntry

-- | LF object carrying local Pi-binder variables ('DVar') and immutable forward DAG references ('DRef').
data DagObj
    = DVar Nat
    | DRef Nat
    | DCon Nat
    | DApp DagObj DagObj
    deriving (Eq, Show)

-- | LF type family carrying 'DagObj' arguments.
data DagFam
    = DFCon Nat
    | DFPi DagFam DagFam
    | DFApp DagFam DagObj
    deriving (Eq, Show)

-- | One verified entry stored on the checker's reverse-ordered tape.
data DagSlot
    = MkDagSlot LFDagEntry DagFam
    deriving (Eq, Show)

--------------------------------------------------------------------------------
-- Lifting between LF syntax and DAG syntax + specification unfolding
--------------------------------------------------------------------------------

-- | Helper combining lifted application subterms.
liftObjApp :: Maybe DagObj -> Maybe DagObj -> Maybe DagObj
liftObjApp Nothing _ = Nothing
liftObjApp (Just _) Nothing = Nothing
liftObjApp (Just f) (Just a) = Just (DApp f a)

-- | Lift a first-order 'LFObj' into 'DagObj' (fails closed on 'LOLam'/'LOCast').
liftObj :: LFObj -> Maybe DagObj
liftObj (LOVar x) = Just (DVar x)
liftObj (LOCon c) = Just (DCon c)
liftObj (LOApp f a) = liftObjApp (liftObj f) (liftObj a)
liftObj (LOLam _ _) = Nothing
liftObj (LOCast _ _) = Nothing

-- | Helper combining lifted Pi domain and codomain.
liftFamPi :: Maybe DagFam -> Maybe DagFam -> Maybe DagFam
liftFamPi Nothing _ = Nothing
liftFamPi (Just _) Nothing = Nothing
liftFamPi (Just a) (Just b) = Just (DFPi a b)

-- | Helper combining lifted family application.
liftFamApp :: Maybe DagFam -> Maybe DagObj -> Maybe DagFam
liftFamApp Nothing _ = Nothing
liftFamApp (Just _) Nothing = Nothing
liftFamApp (Just a) (Just m) = Just (DFApp a m)

-- | Lift a first-order 'LFFam' into 'DagFam' (fails closed if any embedded object is not first-order).
liftFam :: LFFam -> Maybe DagFam
liftFam (LFCon c) = Just (DFCon c)
liftFam (LFPi a b) = liftFamPi (liftFam a) (liftFam b)
liftFam (LFApp a m) = liftFamApp (liftFam a) (liftObj m)

-- | Apply a 'DagObj' head to a list of forward node IDs.
dagAppSpineAcc :: DagObj -> List Nat -> DagObj
dagAppSpineAcc acc [] = acc
dagAppSpineAcc acc (i : is) = dagAppSpineAcc (DApp acc (DRef i)) is

-- | Turn a 'DagApp c args' entry into its 1-step 'DagObj' expansion.
entryToDagObj :: LFDagEntry -> DagObj
entryToDagObj (DagApp c args) = dagAppSpineAcc (DCon c) args

-- | Forget a reference-free 'DagObj' into an 'LFObj'.
dagObjToLF :: DagObj -> LFObj
dagObjToLF (DVar x) = LOVar x
dagObjToLF (DRef x) = LOVar x
dagObjToLF (DCon c) = LOCon c
dagObjToLF (DApp f a) = LOApp (dagObjToLF f) (dagObjToLF a)

-- | Forget a reference-free 'DagFam' into an 'LFFam'.
dagFamToLF :: DagFam -> LFFam
dagFamToLF (DFCon c) = LFCon c
dagFamToLF (DFPi a b) = LFPi (dagFamToLF a) (dagFamToLF b)
dagFamToLF (DFApp a m) = LFApp (dagFamToLF a) (dagObjToLF m)

-- | Helper selecting replacement or original 'DRef' in 'substDRefObj'.
substDRefMatch :: Bool -> DagObj -> Nat -> DagObj
substDRefMatch True rep _ = rep
substDRefMatch False _ i = DRef i

-- | Replace every @DRef target@ with @rep@ inside a 'DagObj'.
substDRefObj :: Nat -> DagObj -> DagObj -> DagObj
substDRefObj _ _ (DVar x) = DVar x
substDRefObj target rep (DRef i) = substDRefMatch (eqNat i target) rep i
substDRefObj _ _ (DCon c) = DCon c
substDRefObj target rep (DApp f a) = DApp (substDRefObj target rep f) (substDRefObj target rep a)

-- | Replace every @DRef target@ with @rep@ inside a 'DagFam'.
substDRefFam :: Nat -> DagObj -> DagFam -> DagFam
substDRefFam _ _ (DFCon c) = DFCon c
substDRefFam target rep (DFPi a b) = DFPi (substDRefFam target rep a) (substDRefFam target rep b)
substDRefFam target rep (DFApp a m) = DFApp (substDRefFam target rep a) (substDRefObj target rep m)

{- | Specification unfolding of a 'DagObj' against a reverse tape of length @n@
(strictly structural on the tape, never invoked at check time).
-}
unfoldObj :: Nat -> List DagSlot -> DagObj -> LFObj
unfoldObj _ [] obj = dagObjToLF obj
unfoldObj Zero _ obj = dagObjToLF obj
unfoldObj (Succ n) (MkDagSlot entry _ : rest) obj =
    unfoldObj n rest (substDRefObj n (entryToDagObj entry) obj)

-- | Specification unfolding of a 'DagFam' against a reverse tape of length @n@.
unfoldFam :: Nat -> List DagSlot -> DagFam -> LFFam
unfoldFam _ [] fam = dagFamToLF fam
unfoldFam Zero _ fam = dagFamToLF fam
unfoldFam (Succ n) (MkDagSlot entry _ : rest) fam =
    unfoldFam n rest (substDRefFam n (entryToDagObj entry) fam)

--------------------------------------------------------------------------------
-- De Bruijn shifting and substitution on DagObj / DagFam (DRef is immutable)
--------------------------------------------------------------------------------

-- | Shift local 'DVar' binders @>= c@ up by 1; 'DRef' is untouched.
shiftDagObj :: Nat -> DagObj -> DagObj
shiftDagObj c (DVar x) = DVar (shiftVar c x)
shiftDagObj _ (DRef i) = DRef i
shiftDagObj _ (DCon k) = DCon k
shiftDagObj c (DApp f a) = DApp (shiftDagObj c f) (shiftDagObj c a)

-- | Variable substitution helper for 'substDagObj'.
substDagVar :: DagObj -> Maybe Nat -> DagObj
substDagVar u Nothing = u
substDagVar _ (Just y) = DVar y

-- | Substitute @u@ for local 'DVar' @c@ in a 'DagObj'; 'DRef' is untouched.
substDagObj :: Nat -> DagObj -> DagObj -> DagObj
substDagObj c u (DVar x) = substDagVar u (thick c x)
substDagObj _ _ (DRef i) = DRef i
substDagObj _ _ (DCon k) = DCon k
substDagObj c u (DApp f a) = DApp (substDagObj c u f) (substDagObj c u a)

-- | Substitute @u@ for local 'DVar' @c@ in a 'DagFam'.
substDagFam :: Nat -> DagObj -> DagFam -> DagFam
substDagFam _ _ (DFCon k) = DFCon k
substDagFam c u (DFPi a b) = DFPi (substDagFam c u a) (substDagFam (Succ c) (shiftDagObj Zero u) b)
substDagFam c u (DFApp a m) = DFApp (substDagFam c u a) (substDagObj c u m)

--------------------------------------------------------------------------------
-- Tape lookup and O(1) hash-consed structural equality with 1-step expansion
--------------------------------------------------------------------------------

-- | Helper comparing node ID @i@ against head index @n@ of a reverse tape.
lookupDagAt :: Bool -> Nat -> Nat -> DagSlot -> List DagSlot -> Maybe DagSlot
lookupDagAt True _ _ slot _ = Just slot
lookupDagAt False n i _ rest = lookupDag n i rest

-- | Look up forward node ID @i@ in a reverse tape of length @len@ (fails closed if @i >= len@).
lookupDag :: Nat -> Nat -> List DagSlot -> Maybe DagSlot
lookupDag _ _ [] = Nothing
lookupDag Zero _ _ = Nothing
lookupDag (Succ n) i (slot : rest) = lookupDagAt (eqNat i n) n i slot rest

-- | Structural AST size of a 'DagObj'.
dagObjSize :: DagObj -> Nat
dagObjSize (DVar _) = Succ Zero
dagObjSize (DRef _) = Succ Zero
dagObjSize (DCon _) = Succ Zero
dagObjSize (DApp f a) = Succ (plus (dagObjSize f) (dagObjSize a))

-- | Structural AST size of a 'DagFam'.
dagFamSize :: DagFam -> Nat
dagFamSize (DFCon _) = Succ Zero
dagFamSize (DFPi a b) = Succ (plus (dagFamSize a) (dagFamSize b))
dagFamSize (DFApp a m) = Succ (plus (dagFamSize a) (dagObjSize m))

-- | Extract the 'LFDagEntry' from a 'DagSlot'.
slotEntry :: DagSlot -> LFDagEntry
slotEntry (MkDagSlot entry _) = entry

-- | Expand forward node ID @i@ one step to its 'entryToDagObj' definition.
expandDagRef :: Maybe DagSlot -> Maybe DagObj
expandDagRef Nothing = Nothing
expandDagRef (Just slot) = Just (entryToDagObj (slotEntry slot))

-- | One pending equality obligation in the linear worklist checker 'eqDagTasks'.
data EqTask
    = EqObj DagObj DagObj
    | EqFam DagFam DagFam
    deriving (Eq, Show)

-- | Continue the equality worklist if the head comparison succeeded.
eqDagCont :: Bool -> Nat -> Nat -> List DagSlot -> List EqTask -> Bool
eqDagCont False _ _ _ _ = False
eqDagCont True fuel n tape rest = eqDagTasks fuel n tape rest

-- | Expand a left 'DRef' one step and resume the worklist.
eqDagExpandL :: Nat -> Nat -> List DagSlot -> Maybe DagObj -> DagObj -> List EqTask -> Bool
eqDagExpandL _ _ _ Nothing _ _ = False
eqDagExpandL fuel n tape (Just o1) o2 rest = eqDagTasks fuel n tape (EqObj o1 o2 : rest)

-- | Expand a right 'DRef' one step and resume the worklist.
eqDagExpandR :: Nat -> Nat -> List DagSlot -> DagObj -> Maybe DagObj -> List EqTask -> Bool
eqDagExpandR _ _ _ _ Nothing _ = False
eqDagExpandR fuel n tape o1 (Just o2) rest = eqDagTasks fuel n tape (EqObj o1 o2 : rest)

-- | Fast path for comparing two 'DRef's: O(1) on identical IDs, else 1-step expansion.
eqDagRef :: Bool -> Nat -> Nat -> List DagSlot -> Nat -> Nat -> List EqTask -> Bool
eqDagRef True fuel n tape _ _ rest = eqDagTasks fuel n tape rest
eqDagRef False fuel n tape i j rest =
    eqDagExpandL fuel n tape (expandDagRef (lookupDag n i tape)) (DRef j) rest

{- | Tail-recursive linear-pass DAG-aware equality worklist. Eliminates
exponential @andBool@ re-evaluation during soundness and reflection proofs.
-}
eqDagTasks :: Nat -> Nat -> List DagSlot -> List EqTask -> Bool
eqDagTasks _ _ _ [] = True
eqDagTasks Zero _ _ (_ : _) = False
eqDagTasks (Succ fuel) n tape (EqObj (DVar x) (DVar y) : rest) = eqDagCont (eqNat x y) fuel n tape rest
eqDagTasks (Succ fuel) n tape (EqObj (DCon x) (DCon y) : rest) = eqDagCont (eqNat x y) fuel n tape rest
eqDagTasks (Succ fuel) n tape (EqObj (DRef i) (DRef j) : rest) = eqDagRef (eqNat i j) fuel n tape i j rest
eqDagTasks (Succ fuel) n tape (EqObj (DRef i) (DCon c) : rest) = eqDagExpandL fuel n tape (expandDagRef (lookupDag n i tape)) (DCon c) rest
eqDagTasks (Succ fuel) n tape (EqObj (DRef i) (DApp f a) : rest) = eqDagExpandL fuel n tape (expandDagRef (lookupDag n i tape)) (DApp f a) rest
eqDagTasks (Succ _) _ _ (EqObj (DRef _) (DVar _) : _) = False
eqDagTasks (Succ fuel) n tape (EqObj (DCon c) (DRef j) : rest) = eqDagExpandR fuel n tape (DCon c) (expandDagRef (lookupDag n j tape)) rest
eqDagTasks (Succ fuel) n tape (EqObj (DApp f a) (DRef j) : rest) = eqDagExpandR fuel n tape (DApp f a) (expandDagRef (lookupDag n j tape)) rest
eqDagTasks (Succ _) _ _ (EqObj (DVar _) (DRef _) : _) = False
eqDagTasks (Succ fuel) n tape (EqObj (DApp f1 a1) (DApp f2 a2) : rest) = eqDagTasks fuel n tape (EqObj f1 f2 : EqObj a1 a2 : rest)
eqDagTasks (Succ _) _ _ (EqObj (DVar _) (DCon _) : _) = False
eqDagTasks (Succ _) _ _ (EqObj (DVar _) (DApp _ _) : _) = False
eqDagTasks (Succ _) _ _ (EqObj (DCon _) (DVar _) : _) = False
eqDagTasks (Succ _) _ _ (EqObj (DCon _) (DApp _ _) : _) = False
eqDagTasks (Succ _) _ _ (EqObj (DApp _ _) (DVar _) : _) = False
eqDagTasks (Succ _) _ _ (EqObj (DApp _ _) (DCon _) : _) = False
eqDagTasks (Succ fuel) n tape (EqFam (DFCon x) (DFCon y) : rest) = eqDagCont (eqNat x y) fuel n tape rest
eqDagTasks (Succ fuel) n tape (EqFam (DFPi a1 b1) (DFPi a2 b2) : rest) = eqDagTasks fuel n tape (EqFam a1 a2 : EqFam b1 b2 : rest)
eqDagTasks (Succ fuel) n tape (EqFam (DFApp a1 m1) (DFApp a2 m2) : rest) = eqDagTasks fuel n tape (EqFam a1 a2 : EqObj m1 m2 : rest)
eqDagTasks (Succ _) _ _ (EqFam (DFCon _) (DFPi _ _) : _) = False
eqDagTasks (Succ _) _ _ (EqFam (DFCon _) (DFApp _ _) : _) = False
eqDagTasks (Succ _) _ _ (EqFam (DFPi _ _) (DFCon _) : _) = False
eqDagTasks (Succ _) _ _ (EqFam (DFPi _ _) (DFApp _ _) : _) = False
eqDagTasks (Succ _) _ _ (EqFam (DFApp _ _) (DFCon _) : _) = False
eqDagTasks (Succ _) _ _ (EqFam (DFApp _ _) (DFPi _ _) : _) = False

-- | Linear worklist fuel bound @1 + 2*n + 3*(|f1| + |f2|)@.
eqDagFuel :: Nat -> DagFam -> DagFam -> Nat
eqDagFuel n f1 f2 =
    Succ (plus (doubleNat n) (plus (doubleNat (plus (dagFamSize f1) (dagFamSize f2))) (plus (dagFamSize f1) (dagFamSize f2))))

{- | Fuel-bounded DAG-aware equality on 'DagObj': O(1) on matching 'DRef's,
with 1-step lazy expansion when comparing a 'DRef' against a rule-schema term.
-}
eqDagObj :: Nat -> Nat -> List DagSlot -> DagObj -> DagObj -> Bool
eqDagObj fuel n tape o1 o2 = eqDagTasks fuel n tape [EqObj o1 o2]

-- | Fuel-bounded DAG-aware equality on 'DagFam'.
eqDagFam :: Nat -> Nat -> List DagSlot -> DagFam -> DagFam -> Bool
eqDagFam fuel n tape f1 f2 = eqDagTasks fuel n tape [EqFam f1 f2]

--------------------------------------------------------------------------------
-- Logic-agnostic flat DAG LF checker (~50 lines)
--------------------------------------------------------------------------------

-- | Continue checking remaining argument indices after verifying one Pi domain match.
checkDagArgsCheck :: Nat -> List DagSlot -> DagFam -> Nat -> List Nat -> Bool -> Maybe DagFam
checkDagArgsCheck _ _ _ _ _ False = Nothing
checkDagArgsCheck n tape cod i rest True = checkDagArgs n tape (substDagFam Zero (DRef i) cod) rest

-- | Compare a resolved 'DagSlot' type against Pi domain @dom@.
checkDagArgsSlot :: Nat -> List DagSlot -> DagFam -> DagFam -> Nat -> List Nat -> DagSlot -> Maybe DagFam
checkDagArgsSlot n tape dom cod i rest (MkDagSlot _ argTy) =
    checkDagArgsCheck
        n
        tape
        cod
        i
        rest
        (eqDagFam (eqDagFuel n argTy dom) n tape argTy dom)

-- | Verify one argument node @i@ against expected Pi domain @dom@.
checkDagArgsLook :: Nat -> List DagSlot -> DagFam -> DagFam -> Nat -> List Nat -> Maybe DagSlot -> Maybe DagFam
checkDagArgsLook _ _ _ _ _ _ Nothing = Nothing
checkDagArgsLook n tape dom cod i rest (Just slot) = checkDagArgsSlot n tape dom cod i rest slot

-- | Check an argument index spine @[i_1, ..., i_m]@ against a 'DagFam' Pi telescope.
checkDagArgs :: Nat -> List DagSlot -> DagFam -> List Nat -> Maybe DagFam
checkDagArgs _ _ fam [] = Just fam
checkDagArgs _ _ (DFCon _) (_ : _) = Nothing
checkDagArgs _ _ (DFApp _ _) (_ : _) = Nothing
checkDagArgs n tape (DFPi dom cod) (i : rest) =
    checkDagArgsLook n tape dom cod i rest (lookupDag n i tape)

-- | Lift a looked-up constant type before checking its argument spine.
checkDagEntryLift :: Nat -> List DagSlot -> List Nat -> Maybe DagFam -> Maybe DagFam
checkDagEntryLift _ _ _ Nothing = Nothing
checkDagEntryLift n tape args (Just fam) = checkDagArgs n tape fam args

-- | Look up constant declaration before lifting its family.
checkDagEntryLook :: Nat -> List DagSlot -> List Nat -> Maybe LFFam -> Maybe DagFam
checkDagEntryLook _ _ _ Nothing = Nothing
checkDagEntryLook n tape args (Just fam) = checkDagEntryLift n tape args (liftFam fam)

-- | Check one 'LFDagEntry' against 'LFSig' and the already-verified prefix tape.
checkDagEntry :: LFSig -> Nat -> List DagSlot -> LFDagEntry -> Maybe DagFam
checkDagEntry sig n tape (DagApp c args) =
    checkDagEntryLook n tape args (lookupFam c (sigObjDecls sig))

-- | Push one verified DAG entry onto the tape and continue.
checkLFDagNext :: LFSig -> Nat -> List DagSlot -> LFDagEntry -> LFDag -> Maybe DagFam -> Maybe (Tuple2 Nat (List DagSlot))
checkLFDagNext _ _ _ _ _ Nothing = Nothing
checkLFDagNext sig n tape entry rest (Just fam) =
    checkLFDagSteps sig (Succ n) (MkDagSlot entry fam : tape) rest

-- | Verify every entry of an 'LFDag' left-to-right, returning @(len, revTape)@.
checkLFDagSteps :: LFSig -> Nat -> List DagSlot -> LFDag -> Maybe (Tuple2 Nat (List DagSlot))
checkLFDagSteps _ n tape [] = Just (n, tape)
checkLFDagSteps sig n tape (entry : rest) =
    checkLFDagNext sig n tape entry rest (checkDagEntry sig n tape entry)

-- | Compare the final DAG entry's synthesized type against the lifted expected 'LFFam'.
checkLFDagTarget :: Nat -> List DagSlot -> DagFam -> Maybe DagFam -> Bool
checkLFDagTarget _ _ _ Nothing = False
checkLFDagTarget n tape got (Just expected) =
    eqDagFam (eqDagFuel n got expected) n tape got expected

-- | Check the head slot of a non-empty verified reverse tape against @expected@.
checkLFDagHead :: LFFam -> Nat -> List DagSlot -> DagSlot -> Bool
checkLFDagHead expected n tape (MkDagSlot _ got) = checkLFDagTarget n tape got (liftFam expected)

-- | Check a verified reverse tape list against @expected@.
checkLFDagList :: LFFam -> Nat -> List DagSlot -> Bool
checkLFDagList _ _ [] = False
checkLFDagList expected n (slot : rest) = checkLFDagHead expected n (slot : rest) slot

-- | Check a verified @(len, revTape)@ pair against @expected@.
checkLFDagPair :: LFFam -> Tuple2 Nat (List DagSlot) -> Bool
checkLFDagPair expected (n, tape) = checkLFDagList expected n tape

-- | Finish top-level 'checkLFDag' on the verified reverse tape.
checkLFDagRes :: LFFam -> Maybe (Tuple2 Nat (List DagSlot)) -> Bool
checkLFDagRes _ Nothing = False
checkLFDagRes expected (Just p) = checkLFDagPair expected p

{- | Top-level ~80-line logic-agnostic verifier for flat DAG LF certificates.
Checks every entry of @dag@ once in topological order and verifies the final
entry's type matches @expected@.
-}
checkLFDag :: LFSig -> LFDag -> LFFam -> Bool
checkLFDag sig dag expected = checkLFDagRes expected (checkLFDagSteps sig Zero [] dag)

-- | Unfold the final entry on a non-empty reverse slot tape.
unfoldDagEnd :: Nat -> List DagSlot -> LFObj
unfoldDagEnd _ [] = LOCon Zero
unfoldDagEnd Zero (_ : _) = LOCon Zero
unfoldDagEnd (Succ m) (slot : rest) = unfoldObj (Succ m) (slot : rest) (DRef m)

-- | Build the reverse slot tape of a DAG (without type-checking) for specification unfolding.
unfoldDagGo :: Nat -> List DagSlot -> LFDag -> LFObj
unfoldDagGo n tape [] = unfoldDagEnd n tape
unfoldDagGo n tape (entry : rest) =
    unfoldDagGo (Succ n) (MkDagSlot entry (DFCon Zero) : tape) rest

-- | Specification unfolding of a flat 'LFDag' to its equivalent tree 'LFObj'.
unfoldDag :: LFDag -> LFObj
unfoldDag dag = unfoldDagGo Zero [] dag

--------------------------------------------------------------------------------
-- Compact bijective-base-2 prefix bit codec (O(log n) bits per Nat)
--------------------------------------------------------------------------------

-- | Helper advancing @divMod2@ by one step.
divMod2Step :: Tuple2 Nat Bool -> Tuple2 Nat Bool
divMod2Step (q, b) = (Succ q, b)

-- | Compute @(q, b)@ with @m = 2*q + (if b then 1 else 0)@ structurally on @m@.
divMod2 :: Nat -> Tuple2 Nat Bool
divMod2 Zero = (Zero, False)
divMod2 (Succ Zero) = (Zero, True)
divMod2 (Succ (Succ m)) = divMod2Step (divMod2 m)

-- | Helper computing bit length from a 'divMod2' quotient.
binNatBitLenStep :: Nat -> Tuple2 Nat Bool -> Nat
binNatBitLenStep fuel (q, _) = Succ (Succ (binNatBitLenAt fuel q))

-- | Fuel-bounded bit length of bijective-base-2 coded 'Nat'.
binNatBitLenAt :: Nat -> Nat -> Nat
binNatBitLenAt Zero _ = Succ Zero
binNatBitLenAt (Succ _) Zero = Succ Zero
binNatBitLenAt (Succ fuel) (Succ m) = binNatBitLenStep fuel (divMod2 m)

-- | Exact bit length of bijective-base-2 coded 'Nat'.
binNatBitLen :: Nat -> Nat
binNatBitLen n = binNatBitLenAt n n

-- | Emit one bijective-base-2 digit (@10@ for odd @2q+1@, @11@ for even @2q+2@).
encodeBinNatStep :: Nat -> Tuple2 Nat Bool -> List Bit -> List Bit
encodeBinNatStep fuel (q, False) acc = B1 : B0 : encodeBinNatAt fuel q acc
encodeBinNatStep fuel (q, True) acc = B1 : B1 : encodeBinNatAt fuel q acc

-- | Fuel-bounded bijective-base-2 prefix encoder for 'Nat'.
encodeBinNatAt :: Nat -> Nat -> List Bit -> List Bit
encodeBinNatAt Zero _ acc = B0 : acc
encodeBinNatAt (Succ _) Zero acc = B0 : acc
encodeBinNatAt (Succ fuel) (Succ m) acc = encodeBinNatStep fuel (divMod2 m) acc

-- | Append compact O(log n) bijective-base-2 prefix code of 'Nat' onto @acc@.
encodeBinNatAcc :: Nat -> List Bit -> List Bit
encodeBinNatAcc n acc = encodeBinNatAt n n acc

-- | Exact bit length of prefix-coded 'List Nat'.
natListBitLen :: List Nat -> Nat
natListBitLen [] = Succ Zero
natListBitLen (x : xs) = Succ (plus (binNatBitLen x) (natListBitLen xs))

-- | Append prefix-coded 'List Nat' (@0@ for nil, @1 ++ x ++ rest@ for cons).
encodeNatListAcc :: List Nat -> List Bit -> List Bit
encodeNatListAcc [] acc = B0 : acc
encodeNatListAcc (x : xs) acc = B1 : encodeBinNatAcc x (encodeNatListAcc xs acc)

-- | Exact bit length of one prefix-coded 'LFDagEntry'.
dagEntryBitLen :: LFDagEntry -> Nat
dagEntryBitLen (DagApp c args) = plus (binNatBitLen c) (natListBitLen args)

-- | Append prefix-coded 'LFDagEntry'.
encodeDagEntryAcc :: LFDagEntry -> List Bit -> List Bit
encodeDagEntryAcc (DagApp c args) acc = encodeBinNatAcc c (encodeNatListAcc args acc)

-- | Exact bit length of a prefix-coded 'LFDag'.
lfDagBitLen :: LFDag -> Nat
lfDagBitLen [] = Succ Zero
lfDagBitLen (e : es) = Succ (plus (dagEntryBitLen e) (lfDagBitLen es))

-- | Append prefix-coded 'LFDag'.
encodeLFDagAcc :: LFDag -> List Bit -> List Bit
encodeLFDagAcc [] acc = B0 : acc
encodeLFDagAcc (e : es) acc = B1 : encodeDagEntryAcc e (encodeLFDagAcc es acc)

-- | Encode a flat 'LFDag' into its compact prefix-free bit stream.
encodeLFDagBits :: LFDag -> List Bit
encodeLFDagBits dag = encodeLFDagAcc dag []

-- | Double a Peano 'Nat'.
doubleNat :: Nat -> Nat
doubleNat Zero = Zero
doubleNat (Succ n) = Succ (Succ (doubleNat n))

-- | Reconstruct @2q+1@ or @2q+2@ from a decoded quotient @q@.
decodeBinNatStep :: Bool -> Maybe (Tuple2 Nat (List Bit)) -> Maybe (Tuple2 Nat (List Bit))
decodeBinNatStep _ Nothing = Nothing
decodeBinNatStep False (Just (q, rest)) = Just (Succ (doubleNat q), rest)
decodeBinNatStep True (Just (q, rest)) = Just (Succ (Succ (doubleNat q)), rest)

-- | Fuel-bounded prefix decoder for bijective-base-2 'Nat'.
decodeBinNatAt :: Nat -> List Bit -> Maybe (Tuple2 Nat (List Bit))
decodeBinNatAt Zero _ = Nothing
decodeBinNatAt (Succ _) [] = Nothing
decodeBinNatAt (Succ _) (B0 : bs) = Just (Zero, bs)
decodeBinNatAt (Succ _) (B1 : []) = Nothing
decodeBinNatAt (Succ k) (B1 : B0 : bs) = decodeBinNatStep False (decodeBinNatAt k bs)
decodeBinNatAt (Succ k) (B1 : B1 : bs) = decodeBinNatStep True (decodeBinNatAt k bs)

-- | Combine decoded head and tail of 'List Nat'.
decodeNatListCons2 :: Nat -> Maybe (Tuple2 (List Nat) (List Bit)) -> Maybe (Tuple2 (List Nat) (List Bit))
decodeNatListCons2 _ Nothing = Nothing
decodeNatListCons2 x (Just (xs, rest)) = Just (x : xs, rest)

-- | Continue decoding a 'List Nat' after its head element.
decodeNatListCons1 :: Nat -> Maybe (Tuple2 Nat (List Bit)) -> Maybe (Tuple2 (List Nat) (List Bit))
decodeNatListCons1 _ Nothing = Nothing
decodeNatListCons1 k (Just (x, rest)) = decodeNatListCons2 x (decodeNatListAt k rest)

-- | Fuel-bounded prefix decoder for 'List Nat'.
decodeNatListAt :: Nat -> List Bit -> Maybe (Tuple2 (List Nat) (List Bit))
decodeNatListAt Zero _ = Nothing
decodeNatListAt (Succ _) [] = Nothing
decodeNatListAt (Succ _) (B0 : bs) = Just ([], bs)
decodeNatListAt (Succ k) (B1 : bs) = decodeNatListCons1 k (decodeBinNatAt k bs)

-- | Finish decoding a 'DagApp' entry after its constant ID.
decodeDagEntry2 :: Nat -> Maybe (Tuple2 (List Nat) (List Bit)) -> Maybe (Tuple2 LFDagEntry (List Bit))
decodeDagEntry2 _ Nothing = Nothing
decodeDagEntry2 c (Just (args, rest)) = Just (DagApp c args, rest)

-- | Continue decoding a 'DagApp' entry after decoding its constant ID.
decodeDagEntry1 :: Nat -> Maybe (Tuple2 Nat (List Bit)) -> Maybe (Tuple2 LFDagEntry (List Bit))
decodeDagEntry1 _ Nothing = Nothing
decodeDagEntry1 k (Just (c, rest)) = decodeDagEntry2 c (decodeNatListAt k rest)

-- | Fuel-bounded prefix decoder for 'LFDagEntry'.
decodeDagEntryAt :: Nat -> List Bit -> Maybe (Tuple2 LFDagEntry (List Bit))
decodeDagEntryAt k bs = decodeDagEntry1 k (decodeBinNatAt k bs)

-- | Combine decoded entry and DAG tail.
decodeLFDagCons2 :: LFDagEntry -> Maybe (Tuple2 LFDag (List Bit)) -> Maybe (Tuple2 LFDag (List Bit))
decodeLFDagCons2 _ Nothing = Nothing
decodeLFDagCons2 e (Just (es, rest)) = Just (e : es, rest)

-- | Continue decoding an 'LFDag' tail after one entry.
decodeLFDagCons1 :: Nat -> Maybe (Tuple2 LFDagEntry (List Bit)) -> Maybe (Tuple2 LFDag (List Bit))
decodeLFDagCons1 _ Nothing = Nothing
decodeLFDagCons1 k (Just (e, rest)) = decodeLFDagCons2 e (decodeLFDagAt k rest)

-- | Fuel-bounded prefix decoder for 'LFDag'.
decodeLFDagAt :: Nat -> List Bit -> Maybe (Tuple2 LFDag (List Bit))
decodeLFDagAt Zero _ = Nothing
decodeLFDagAt (Succ _) [] = Nothing
decodeLFDagAt (Succ _) (B0 : bs) = Just ([], bs)
decodeLFDagAt (Succ k) (B1 : bs) = decodeLFDagCons1 k (decodeDagEntryAt k bs)

-- | Accept a decoded 'LFDag' only when zero trailing bits remain.
decodeLFDagFinish :: Maybe (Tuple2 LFDag (List Bit)) -> Maybe LFDag
decodeLFDagFinish Nothing = Nothing
decodeLFDagFinish (Just (dag, [])) = Just dag
decodeLFDagFinish (Just (_, _ : _)) = Nothing

-- | Decode a complete bit stream into a flat 'LFDag'.
decodeLFDagBits :: List Bit -> Maybe LFDag
decodeLFDagBits bs = decodeLFDagFinish (decodeLFDagAt (lenBits bs) bs)
