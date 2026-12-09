{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and source-table functions for resource-aware
substructural bracket abstraction (@BCI@, @BCK@, @BCIW@, @SK@) and 4-corner
one-point tree lowering (@zeta@, @kappa@, Rosser @rho@, Barker @iota@).

Kept in a dedicated plain-ADT module so every resource classifier, bracket
abstractor, weak-head reducer, and one-point compiler exports compiled
source tables before "Data.Logic.Hilbert.Substructural.Properties.Dependent" uses them in types.

See Note [WHNF-preserving substructural bracket abstraction].
-}
module Data.Logic.Hilbert.Substructural.Dependent (
    -- * Pure-lambda resource analysis, classification, and BLC bridge
    boolToNatP (..),
    countFreeP (..),
    joinTier (..),
    certToTier (..),
    binderTierFromCount (..),
    classifyPTier (..),
    ExamplePTag (..),
    examplePTerm (..),
    yTrompP,
    deltaP,
    omegaP,
    etaOmegaP,
    linearEtaOmegaP,
    ExampleHTag (..),
    exampleHTerm (..),
    deltaHBCIW,
    omegaHBCIW,
    deltaHSK,
    omegaHSK,
    ltermToPTerm (..),

    -- * Parallel substitution, variable probing, and deterministic weak-head reduction on PTerm
    shiftPN (..),
    lookupTailP (..),
    lookupAtDepthP (..),
    psubstP (..),
    appSpineP (..),
    varListP (..),
    appVarsP (..),
    isLamP (..),
    whnfStepApp (..),
    whnfStepP (..),
    whnfStepsP (..),
    whnfSteps10 (..),

    -- * WHNF-preserving substructural bracket abstraction on HTerm
    countFreeH (..),
    freeInH (..),
    elimUnused (..),
    elimRightB (..),
    elimLeftC (..),
    elimBoth (..),
    elimAppDispatch (..),
    elimUsed (..),
    elimVarBranch (..),
    elimVarH (..),
    abstractPTermApp (..),
    abstractPTermLam (..),
    abstractPTerm (..),
    lookupTailH (..),
    psubstH (..),
    appSpineH (..),
    varListH (..),
    appVarsH (..),

    -- * 4-corner one-point tree lowering (zeta, kappa, rho, iota) and bitstreams
    tierBasis (..),
    IotaPrim (..),
    IotaBTag (..),
    IotaComb (..),
    iotaPrimTree (..),
    iotaBTree (..),
    iotaCombTree (..),
    iotaI,
    iotaK,
    iotaS,
    iotaB,
    iotaC,
    iotaW,
    compileSKToIotaTree (..),
    compileOnePoint (..),
    expandOnePointOpen (..),
    lowerMaybeTree (..),
    lowerMaybeBits (..),
    extractAutoTree (..),
    lowerPTermToOnePoint (..),
    lowerPTermToOnePointBits (..),
    lowerAutoOnePoint (..),
    lowerAutoOnePointBits (..),
) where

import Data.Lambda.Dependent (LTerm (..))
import Data.Logic.Hilbert.Dependent (
    HTerm (..),
    PTerm (..),
    Tier (..),
    orBool (..),
    shiftP (..),
    substP (..),
    unshiftH (..),
 )
import Data.Logic.Hilbert.OnePoint.Dependent (
    BasisKind (..),
    BetaTree (..),
    Bit (..),
    CertTier (..),
    basisLeaf (..),
    compileBCIToZeta (..),
    compileBCIWToRho (..),
    compileBCKToKappa (..),
    encodeBetaBits (..),
    expandBetaTree (..),
 )
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [WHNF-preserving substructural bracket abstraction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Unconditional eta-contraction (@\x. f x -> f@ when @x@ is not free in @f@)
is unsound under observable weak-head normal form (WHNF) evaluation in a
lazy calculus. For example, let @Omega = (\x. x x) (\x. x x)@. The lambda
abstraction @\y. Omega y@ is already a WHNF value, whereas eta-contraction
collapses it to @Omega@, which diverges. Similarly, @(\x. \y. x y) Omega@
reduces in one weak-head step to @\y. Omega y@ (a WHNF), whereas compiling
@\x. \y. x y@ via eta-contraction yields @I@, and @I Omega@ diverges.

'elimVarH' omits eta-contraction completely. When the bound variable @c@
occurs only in the right operand of @HApp f a@, 'elimAppDispatch' always
emits @HApp (HApp HB (unshiftH c f)) a'@. In particular, when @a = HVar c@,
@a' = HI@, so @\x. f x@ compiles to @B f' I@. Because @B@ has arity 3,
@B f' I@ is an under-saturated combinator WHNF that does not evaluate @f'@
until a third argument arrives. Every branch of 'elimVarH' emits an
under-saturated combinator spine (@I@, @K e'@, @B f' a'@, @C f' a'@,
@W (C (B B f') a')@, or @S f' a'@), so every abstracted lambda compiles
directly to a combinator WHNF ('elimVarWhnf' in
"Data.Logic.Hilbert.Substructural.Properties.Dependent").

For relevant contraction in 'TierBCIW' (@Rosser rho@), 'elimBoth' emits
@W (C (B B f') a')@ (matching 'deductionBCIW' in "Data.Logic.Hilbert.Bracket.Dependent").
This term uses zero @K@ weakening, is an immediate arity-2 @W@ WHNF, and
reduces in four deterministic head steps (@W -> C -> B -> B@) to
@(f' x) (a' x)@ when applied to @x@.
-}

--------------------------------------------------------------------------------
-- Pure-lambda resource analysis, classification, and BLC bridge
--------------------------------------------------------------------------------

-- | Convert a 'Bool' to a Peano 'Nat' (@True -> 1@, @False -> 0@).
boolToNatP :: Bool -> Nat
boolToNatP True = Succ Zero
boolToNatP False = Zero

-- | Count occurrences of free de Bruijn variable @c@ in a pure lambda term.
countFreeP :: Nat -> PTerm -> Nat
countFreeP c (PVar x) = boolToNatP (eqNat c x)
countFreeP c (PLam b) = countFreeP (Succ c) b
countFreeP c (PApp f a) = plus (countFreeP c f) (countFreeP c a)

-- | Least upper bound in the 4-corner substructural diamond (@BCI < BCK, BCIW < SK@).
joinTier :: Tier -> Tier -> Tier
joinTier TierBCI t = t
joinTier TierBCK TierBCI = TierBCK
joinTier TierBCK TierBCK = TierBCK
joinTier TierBCK TierBCIW = TierSK
joinTier TierBCK TierSK = TierSK
joinTier TierBCIW TierBCI = TierBCIW
joinTier TierBCIW TierBCK = TierSK
joinTier TierBCIW TierBCIW = TierBCIW
joinTier TierBCIW TierSK = TierSK
joinTier TierSK _ = TierSK

-- | Project a 'CertTier' onto the 4-corner substructural 'Tier' diamond.
certToTier :: CertTier -> Tier
certToTier CTierBCI = TierBCI
certToTier CTierBCK = TierBCK
certToTier CTierSystemT = TierBCK
certToTier CTierBCIW = TierBCIW
certToTier CTierSK = TierSK

-- | Map the occurrence count of a lambda binder to its minimal substructural tier.
binderTierFromCount :: Nat -> Tier
binderTierFromCount Zero = TierBCK
binderTierFromCount (Succ Zero) = TierBCI
binderTierFromCount (Succ (Succ _)) = TierBCIW

-- | Classify a pure lambda term into the strongest substructural tier it inhabits.
classifyPTier :: PTerm -> Tier
classifyPTier (PVar _) = TierBCI
classifyPTier (PLam b) = joinTier (binderTierFromCount (countFreeP Zero b)) (classifyPTier b)
classifyPTier (PApp f a) = joinTier (classifyPTier f) (classifyPTier a)

-- | Selector for named pure lambda examples (1-arg for SourceTable).
data ExamplePTag
    = EP_YTromp
    | EP_Delta
    | EP_Omega
    | EP_EtaOmega
    | EP_LinearEtaOmega
    deriving (Eq, Show)

-- | Named pure lambda terms for resource classification and eta-collapse proofs.
examplePTerm :: ExamplePTag -> PTerm
examplePTerm EP_YTromp =
    PLam
        ( PApp
            (PLam (PApp (PVar Zero) (PVar Zero)))
            (PLam (PApp (PVar (Succ Zero)) (PApp (PVar Zero) (PVar Zero))))
        )
examplePTerm EP_Delta = PLam (PApp (PVar Zero) (PVar Zero))
examplePTerm EP_Omega =
    PApp
        (PLam (PApp (PVar Zero) (PVar Zero)))
        (PLam (PApp (PVar Zero) (PVar Zero)))
examplePTerm EP_EtaOmega =
    PLam
        ( PApp
            ( PApp
                (PLam (PApp (PVar Zero) (PVar Zero)))
                (PLam (PApp (PVar Zero) (PVar Zero)))
            )
            (PVar Zero)
        )
examplePTerm EP_LinearEtaOmega =
    PApp
        (PLam (PLam (PApp (PVar (Succ Zero)) (PVar Zero))))
        ( PApp
            (PLam (PApp (PVar Zero) (PVar Zero)))
            (PLam (PApp (PVar Zero) (PVar Zero)))
        )

-- | Tromp's 25-bit fixed-point combinator @\f. (\x. x x) (\x. f (x x))@ in 'PTerm'.
yTrompP :: PTerm
yTrompP = examplePTerm EP_YTromp

-- | Self-application term @delta = \x. x x@.
deltaP :: PTerm
deltaP = examplePTerm EP_Delta

-- | Divergent term @Omega = (\x. x x) (\x. x x)@.
omegaP :: PTerm
omegaP = examplePTerm EP_Omega

-- | WHNF lambda wrapping divergent @Omega@: @\y. Omega y@.
etaOmegaP :: PTerm
etaOmegaP = examplePTerm EP_EtaOmega

-- | One-step WHNF beta redex @(\x. \y. x y) Omega -> \y. Omega y@.
linearEtaOmegaP :: PTerm
linearEtaOmegaP = examplePTerm EP_LinearEtaOmega

-- | Selector for named combinator counterexample terms (1-arg for SourceTable).
data ExampleHTag
    = EH_DeltaBCIW
    | EH_OmegaBCIW
    | EH_DeltaSK
    | EH_OmegaSK
    deriving (Eq, Show)

-- | Named combinator terms used in the eta-collapse divergence counterexample.
exampleHTerm :: ExampleHTag -> HTerm
exampleHTerm EH_DeltaBCIW = HApp HW (HApp (HApp HC (HApp (HApp HB HB) HI)) HI)
exampleHTerm EH_OmegaBCIW =
    HApp
        (HApp HW (HApp (HApp HC (HApp (HApp HB HB) HI)) HI))
        (HApp HW (HApp (HApp HC (HApp (HApp HB HB) HI)) HI))
exampleHTerm EH_DeltaSK = HApp (HApp HS HI) HI
exampleHTerm EH_OmegaSK = HApp (HApp (HApp HS HI) HI) (HApp (HApp HS HI) HI)

-- | Relevant 'TierBCIW' compilation of @delta = \x. x x@.
deltaHBCIW :: HTerm
deltaHBCIW = exampleHTerm EH_DeltaBCIW

-- | Relevant 'TierBCIW' compilation of @Omega@ (unsound eta-contracted target of @etaOmegaP@).
omegaHBCIW :: HTerm
omegaHBCIW = exampleHTerm EH_OmegaBCIW

-- | Unrestricted 'TierSK' compilation of @delta = \x. x x@ (@S I I@).
deltaHSK :: HTerm
deltaHSK = exampleHTerm EH_DeltaSK

-- | Unrestricted 'TierSK' compilation of @Omega = (S I I) (S I I)@.
omegaHSK :: HTerm
omegaHSK = exampleHTerm EH_OmegaSK

-- | Convert a pure 'LTerm' (such as BLC output) into a 'PTerm' (mapping 'LY' to 'yTrompP').
ltermToPTerm :: LTerm -> PTerm
ltermToPTerm (LVar x) = PVar x
ltermToPTerm (LLam b) = PLam (ltermToPTerm b)
ltermToPTerm (LApp f a) = PApp (ltermToPTerm f) (ltermToPTerm a)
ltermToPTerm LY = examplePTerm EP_YTromp
ltermToPTerm (LProbe k) = PVar k

--------------------------------------------------------------------------------
-- Parallel substitution, variable probing, and weak-head reduction on PTerm
--------------------------------------------------------------------------------

-- | Shift free de Bruijn variables in a 'PTerm' at cutoff @Zero@ by @k@.
shiftPN :: Nat -> PTerm -> PTerm
shiftPN Zero t = t
shiftPN (Succ k) t = shiftP Zero (shiftPN k t)

-- | Look up offset @j@ in @es@ shifted by @orig@, or return free variable @orig + r@.
lookupTailP :: Nat -> List PTerm -> Nat -> PTerm
lookupTailP orig [] r = PVar (plus orig r)
lookupTailP orig (e : _) Zero = shiftPN orig e
lookupTailP orig (_ : es) (Succ j) = lookupTailP orig es j

-- | Compare variable @x@ against binder depth @u@ while preserving original indices.
lookupAtDepthP :: Nat -> Nat -> List PTerm -> Nat -> Nat -> PTerm
lookupAtDepthP origU _ es Zero x = lookupTailP origU es x
lookupAtDepthP _ origX _ (Succ _) Zero = PVar origX
lookupAtDepthP origU origX es (Succ u) (Succ x) = lookupAtDepthP origU origX es u x

-- | Parallel capture-avoiding substitution of @es@ starting at binder depth @u@.
psubstP :: Nat -> List PTerm -> PTerm -> PTerm
psubstP u es (PVar x) = lookupAtDepthP u x es u x
psubstP u es (PLam b) = PLam (psubstP (Succ u) es b)
psubstP u es (PApp f a) = PApp (psubstP u es f) (psubstP u es a)

-- | Left-associated application of a 'PTerm' to a list of arguments.
appSpineP :: PTerm -> List PTerm -> PTerm
appSpineP f [] = f
appSpineP f (a : as) = appSpineP (PApp f a) as

-- | Build the distinct free-variable probe list @[PVar k, ..., PVar (k + n - 1)]@.
varListP :: Nat -> Nat -> List PTerm
varListP _ Zero = []
varListP k (Succ n) = PVar k : varListP (Succ k) n

-- | Apply a closed 'PTerm' to @n@ distinct inert free-variable probes @PVar 0 .. PVar (n - 1)@.
appVarsP :: PTerm -> Nat -> PTerm
appVarsP t n = appSpineP t (varListP Zero n)

-- | Test whether a 'PTerm' is a lambda abstraction (weak-head normal value).
isLamP :: PTerm -> Bool
isLamP (PLam _) = True
isLamP (PVar _) = False
isLamP (PApp _ _) = False

-- | Perform one deterministic weak-head beta step on an application @PApp f a@.
whnfStepApp :: PTerm -> PTerm -> PTerm
whnfStepApp (PLam b) a = substP Zero a b
whnfStepApp (PVar x) a = PApp (PVar x) a
whnfStepApp (PApp f1 f2) a = PApp (whnfStepApp f1 f2) a

-- | Perform one deterministic leftmost-outermost weak-head beta step on a 'PTerm'.
whnfStepP :: PTerm -> PTerm
whnfStepP (PApp f a) = whnfStepApp f a
whnfStepP (PVar x) = PVar x
whnfStepP (PLam b) = PLam b

-- | Iterate deterministic weak-head reduction 'whnfStepP' @k@ times.
whnfStepsP :: Nat -> PTerm -> PTerm
whnfStepsP Zero t = t
whnfStepsP (Succ k) t = whnfStepsP k (whnfStepP t)

-- | Iterate deterministic weak-head reduction in blocks of ten steps.
whnfSteps10 :: Nat -> PTerm -> PTerm
whnfSteps10 Zero t = t
whnfSteps10 (Succ k) t =
    whnfSteps10
        k
        (whnfStepsP (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) t)

--------------------------------------------------------------------------------
-- WHNF-preserving substructural bracket abstraction on HTerm
--------------------------------------------------------------------------------

-- | Count occurrences of free de Bruijn variable @c@ in an 'HTerm'.
countFreeH :: Nat -> HTerm -> Nat
countFreeH c (HVar x) = boolToNatP (eqNat c x)
countFreeH _ HB = Zero
countFreeH _ HC = Zero
countFreeH _ HI = Zero
countFreeH _ HK = Zero
countFreeH _ HW = Zero
countFreeH _ HS = Zero
countFreeH c (HApp f a) = plus (countFreeH c f) (countFreeH c a)

-- | Test whether free de Bruijn variable @c@ occurs anywhere in an 'HTerm'.
freeInH :: Nat -> HTerm -> Bool
freeInH c (HVar x) = eqNat c x
freeInH _ HB = False
freeInH _ HC = False
freeInH _ HI = False
freeInH _ HK = False
freeInH _ HW = False
freeInH _ HS = False
freeInH c (HApp f a) = orBool (freeInH c f) (freeInH c a)

-- | Abstract an unused variable @c@ using @K@ when weakening is permitted by @tier@.
elimUnused :: Tier -> Nat -> HTerm -> Maybe HTerm
elimUnused TierBCI _ _ = Nothing
elimUnused TierBCK c e = Just (HApp HK (unshiftH c e))
elimUnused TierBCIW _ _ = Nothing
elimUnused TierSK c e = Just (HApp HK (unshiftH c e))

-- | Build @B f' a'@ from an abstracted right operand (never eta-contracts @B f' I@).
elimRightB :: HTerm -> Maybe HTerm -> Maybe HTerm
elimRightB _ Nothing = Nothing
elimRightB f' (Just a') = Just (HApp (HApp HB f') a')

-- | Build @C f' a'@ from an abstracted left operand.
elimLeftC :: Maybe HTerm -> HTerm -> Maybe HTerm
elimLeftC Nothing _ = Nothing
elimLeftC (Just f') a' = Just (HApp (HApp HC f') a')

-- | Combine abstracted left and right operands when contraction is permitted by @tier@.
elimBoth :: Tier -> Maybe HTerm -> Maybe HTerm -> Maybe HTerm
elimBoth TierBCI _ _ = Nothing
elimBoth TierBCK _ _ = Nothing
elimBoth TierBCIW (Just f') (Just a') =
    Just (HApp HW (HApp (HApp HC (HApp (HApp HB HB) f')) a'))
elimBoth TierBCIW _ _ = Nothing
elimBoth TierSK (Just f') (Just a') = Just (HApp (HApp HS f') a')
elimBoth TierSK _ _ = Nothing

-- | Dispatch application abstraction on @(freeInH c f, freeInH c a)@.
elimAppDispatch :: Tier -> Nat -> HTerm -> HTerm -> Bool -> Bool -> Maybe HTerm
elimAppDispatch tier c f a False True = elimRightB (unshiftH c f) (elimVarH tier c a)
elimAppDispatch tier c f a True False = elimLeftC (elimVarH tier c f) (unshiftH c a)
elimAppDispatch tier c f a True True = elimBoth tier (elimVarH tier c f) (elimVarH tier c a)
elimAppDispatch _ _ _ _ False False = Nothing

-- | Abstract variable @c@ from @e@ when @freeInH c e == True@ without eta-contraction.
elimUsed :: Tier -> Nat -> HTerm -> Maybe HTerm
elimUsed _ _ (HVar _) = Just HI
elimUsed tier c (HApp f a) = elimAppDispatch tier c f a (freeInH c f) (freeInH c a)
elimUsed _ _ HB = Nothing
elimUsed _ _ HC = Nothing
elimUsed _ _ HI = Nothing
elimUsed _ _ HK = Nothing
elimUsed _ _ HW = Nothing
elimUsed _ _ HS = Nothing

-- | Branch on @freeInH c e@ for 'elimVarH'.
elimVarBranch :: Tier -> Nat -> HTerm -> Bool -> Maybe HTerm
elimVarBranch tier c e False = elimUnused tier c e
elimVarBranch tier c e True = elimUsed tier c e

{- | WHNF-preserving substructural bracket abstraction of variable @c@ from an 'HTerm'.
See Note [WHNF-preserving substructural bracket abstraction].
-}
elimVarH :: Tier -> Nat -> HTerm -> Maybe HTerm
elimVarH tier c e = elimVarBranch tier c e (freeInH c e)

-- | Combine abstracted function and argument terms in 'abstractPTerm'.
abstractPTermApp :: Maybe HTerm -> Maybe HTerm -> Maybe HTerm
abstractPTermApp (Just f) (Just a) = Just (HApp f a)
abstractPTermApp _ _ = Nothing

-- | Abstract variable @Zero@ from an optional body term in 'abstractPTerm'.
abstractPTermLam :: Tier -> Maybe HTerm -> Maybe HTerm
abstractPTermLam _ Nothing = Nothing
abstractPTermLam tier (Just hb) = elimVarH tier Zero hb

-- | Bracket-abstract a pure lambda term into an 'HTerm' respecting substructural @tier@.
abstractPTerm :: Tier -> PTerm -> Maybe HTerm
abstractPTerm _ (PVar x) = Just (HVar x)
abstractPTerm tier (PLam b) = abstractPTermLam tier (abstractPTerm tier b)
abstractPTerm tier (PApp f a) = abstractPTermApp (abstractPTerm tier f) (abstractPTerm tier a)

-- | Look up variable @x@ in a parallel combinator environment.
lookupTailH :: List HTerm -> Nat -> HTerm
lookupTailH [] r = HVar r
lookupTailH (h : _) Zero = h
lookupTailH (_ : hs) (Succ j) = lookupTailH hs j

-- | Parallel substitution of @hs@ into an open 'HTerm' (binder-free).
psubstH :: List HTerm -> HTerm -> HTerm
psubstH hs (HVar x) = lookupTailH hs x
psubstH _ HB = HB
psubstH _ HC = HC
psubstH _ HI = HI
psubstH _ HK = HK
psubstH _ HW = HW
psubstH _ HS = HS
psubstH hs (HApp f a) = HApp (psubstH hs f) (psubstH hs a)

-- | Left-associated application of an 'HTerm' to a list of arguments.
appSpineH :: HTerm -> List HTerm -> HTerm
appSpineH f [] = f
appSpineH f (a : as) = appSpineH (HApp f a) as

-- | Build the distinct free-variable probe list @[HVar k, ..., HVar (k + n - 1)]@.
varListH :: Nat -> Nat -> List HTerm
varListH _ Zero = []
varListH k (Succ n) = HVar k : varListH (Succ k) n

-- | Apply a closed 'HTerm' to @n@ distinct inert free-variable probes @HVar 0 .. HVar (n - 1)@.
appVarsH :: HTerm -> Nat -> HTerm
appVarsH h n = appSpineH h (varListH Zero n)

--------------------------------------------------------------------------------
-- 4-corner one-point tree lowering (zeta, kappa, rho, iota) and bitstreams
--------------------------------------------------------------------------------

-- | Map each substructural corner to its canonical one-point basis leaf.
tierBasis :: Tier -> BasisKind
tierBasis TierBCI = BasisZeta
tierBasis TierBCK = BasisKappa
tierBasis TierBCIW = BasisRho
tierBasis TierSK = BasisIota

-- | Level-0 primitive Barker @iota@-trees (@I, K, S@; non-recursive for totality).
data IotaPrim
    = IP_I
    | IP_K
    | IP_S
    deriving (Eq, Show)

-- | Level-1 Barker @iota@-tree tag for @B = S (K S) K@ (non-recursive for totality).
data IotaBTag = IB_B
    deriving (Eq, Show)

-- | Selector for derived Barker @iota@ combinator trees with compiled source tables.
data IotaComb
    = IC_I
    | IC_K
    | IC_S
    | IC_B
    | IC_C
    | IC_W
    deriving (Eq, Show)

-- | Primitive Barker @iota@ binary trees: @I@ (2), @K@ (4), @S@ (5).
iotaPrimTree :: IotaPrim -> BetaTree
iotaPrimTree IP_I = BApp BLeaf BLeaf
iotaPrimTree IP_K = BApp BLeaf (BApp BLeaf (BApp BLeaf BLeaf))
iotaPrimTree IP_S = BApp BLeaf (BApp BLeaf (BApp BLeaf (BApp BLeaf BLeaf)))

-- | Barker @B = S (K S) K@ over @iota@.
iotaBTree :: IotaBTag -> BetaTree
iotaBTree IB_B =
    BApp
        (BApp (iotaPrimTree IP_S) (BApp (iotaPrimTree IP_K) (iotaPrimTree IP_S)))
        (iotaPrimTree IP_K)

-- | Barker @iota@ binary tree for each combinator in @{I, K, S, B, C, W}@ (non-recursive).
iotaCombTree :: IotaComb -> BetaTree
iotaCombTree IC_I = iotaPrimTree IP_I
iotaCombTree IC_K = iotaPrimTree IP_K
iotaCombTree IC_S = iotaPrimTree IP_S
iotaCombTree IC_B = iotaBTree IB_B
iotaCombTree IC_C =
    BApp
        ( BApp
            (iotaPrimTree IP_S)
            (BApp (BApp (iotaBTree IB_B) (iotaBTree IB_B)) (iotaPrimTree IP_S))
        )
        (BApp (iotaPrimTree IP_K) (iotaPrimTree IP_K))
iotaCombTree IC_W =
    BApp
        (BApp (iotaPrimTree IP_S) (iotaPrimTree IP_S))
        (BApp (iotaPrimTree IP_K) (iotaPrimTree IP_I))

-- | Barker @I = iota iota@ (2 leaves).
iotaI :: BetaTree
iotaI = iotaCombTree IC_I

-- | Barker @K = iota (iota (iota iota))@ (4 leaves).
iotaK :: BetaTree
iotaK = iotaCombTree IC_K

-- | Barker @S = iota (iota (iota (iota iota)))@ (5 leaves).
iotaS :: BetaTree
iotaS = iotaCombTree IC_S

-- | Barker @B = S (K S) K@ over @iota@.
iotaB :: BetaTree
iotaB = iotaCombTree IC_B

-- | Barker @C = S (B B S) (K K)@ over @iota@.
iotaC :: BetaTree
iotaC = iotaCombTree IC_C

-- | Barker @W = S S (K I)@ over @iota@.
iotaW :: BetaTree
iotaW = iotaCombTree IC_W

-- | Compile a closed 'HTerm' over @{B, C, I, K, W, S}@ to a Barker @iota@ binary tree.
compileSKToIotaTree :: HTerm -> BetaTree
compileSKToIotaTree HI = iotaCombTree IC_I
compileSKToIotaTree HK = iotaCombTree IC_K
compileSKToIotaTree HS = iotaCombTree IC_S
compileSKToIotaTree HB = iotaCombTree IC_B
compileSKToIotaTree HC = iotaCombTree IC_C
compileSKToIotaTree HW = iotaCombTree IC_W
compileSKToIotaTree (HApp f a) = BApp (compileSKToIotaTree f) (compileSKToIotaTree a)
compileSKToIotaTree (HVar _) = BLeaf

-- | Compile a closed 'HTerm' in @tier@ to its canonical one-point 'BetaTree' (@zeta@/@kappa@/@rho@/@iota@).
compileOnePoint :: Tier -> HTerm -> BetaTree
compileOnePoint TierBCI h = compileBCIToZeta h
compileOnePoint TierBCK h = compileBCKToKappa h
compileOnePoint TierBCIW h = compileBCIWToRho h
compileOnePoint TierSK h = compileSKToIotaTree h

{- | Expand an open or probed 'HTerm' directly to its one-point 'PTerm' in @tier@,
preserving free variable probes (@HVar x -> PVar x@). Agrees with
@expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier h)@ on all
closed terms.
-}
expandOnePointOpen :: Tier -> HTerm -> PTerm
expandOnePointOpen _ (HVar x) = PVar x
expandOnePointOpen tier HB = expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier HB)
expandOnePointOpen tier HC = expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier HC)
expandOnePointOpen tier HI = expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier HI)
expandOnePointOpen tier HK = expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier HK)
expandOnePointOpen tier HW = expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier HW)
expandOnePointOpen tier HS = expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier HS)
expandOnePointOpen tier (HApp f a) = PApp (expandOnePointOpen tier f) (expandOnePointOpen tier a)

-- | Lower an optional 'HTerm' to its one-point 'BetaTree'.
lowerMaybeTree :: Tier -> Maybe HTerm -> Maybe BetaTree
lowerMaybeTree _ Nothing = Nothing
lowerMaybeTree tier (Just h) = Just (compileOnePoint tier h)

-- | Encode an optional 'BetaTree' to its prefix-free bit stream.
lowerMaybeBits :: Maybe BetaTree -> Maybe (List Bit)
lowerMaybeBits Nothing = Nothing
lowerMaybeBits (Just bt) = Just (encodeBetaBits bt)

-- | End-to-end verified lowering from a pure lambda term to a one-point 'BetaTree' at @tier@.
lowerPTermToOnePoint :: Tier -> PTerm -> Maybe BetaTree
lowerPTermToOnePoint tier e = lowerMaybeTree tier (abstractPTerm tier e)

-- | End-to-end verified lowering from a pure lambda term to prefix-free one-point bits at @tier@.
lowerPTermToOnePointBits :: Tier -> PTerm -> Maybe (List Bit)
lowerPTermToOnePointBits tier e = lowerMaybeBits (lowerPTermToOnePoint tier e)

-- | Extract a 'BetaTree' from a guaranteed-succeeding automatic lowering (defaulting to 'BLeaf').
extractAutoTree :: Maybe BetaTree -> BetaTree
extractAutoTree (Just bt) = bt
extractAutoTree Nothing = BLeaf

-- | Automatically classify @e@ into its strongest substructural tier and lower to its one-point tree.
lowerAutoOnePoint :: PTerm -> Tuple2 Tier BetaTree
lowerAutoOnePoint e = (classifyPTier e, extractAutoTree (lowerPTermToOnePoint (classifyPTier e) e))

-- | Automatically classify @e@ into its strongest substructural tier and lower to prefix-free bits.
lowerAutoOnePointBits :: PTerm -> Tuple2 Tier (List Bit)
lowerAutoOnePointBits e = (classifyPTier e, encodeBetaBits (extractAutoTree (lowerPTermToOnePoint (classifyPTier e) e)))
