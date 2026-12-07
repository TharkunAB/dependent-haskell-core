{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and source-table functions for single-combinator
one-point bases (@beta_BCI@, @beta_BCK@, @beta_BCIW@, Rosser @rho@, and Barker
@iota@), normal-order pure-beta evaluation on 'PTerm', Hindley Condensed
Detachment inference on one-point trees, and strongly-normalizing System T
combinators ("DHCore.Dep.Hilbert.SystemT").

Kept in a dedicated plain-ADT module so every encoding, reduction, compilation,
and erasure helper exports compiled source tables before
"DHCore.Dep.Hilbert.LinearBasis" and "DHCore.Dep.Hilbert.SystemT" use them in
types.
-}
module DHCore.Dep.Hilbert.BetaSyntax (
    -- * Bits and binary one-point combinator trees
    Bit (..),
    BetaTree (..),
    sizeTree (..),
    encodeBetaAcc (..),
    encodeBetaBits (..),
    decodeBetaStep (..),
    decodeBetaApp (..),
    decodeBetaAt (..),
    decodeBetaFinish (..),
    lenBits (..),
    decodeBetaBits (..),
    expandBetaTree (..),

    -- * Path-directed pure-beta reducer and compositional normal-form table
    RedexPath (..),
    stepAt (..),
    stepsAt (..),
    InterComb (..),
    interPTerm (..),

    -- * One-point combinator bases (BCI, BCK, BCIW, Rosser rho, Barker iota)
    BasisKind (..),
    CombName (..),
    BasisComb (..),
    basisLeaf (..),
    combPTerm (..),
    basisCombTree (..),
    basisScheme (..),
    betaBCILam,
    betaBCIB,
    betaBCIC,
    betaBCII,
    betaBCIScheme,
    compileBCIToBeta (..),
    betaBCKLam,
    betaBCKI,
    betaBCKK,
    betaBCKC,
    betaBCKB,
    betaBCKScheme,
    compileBCKToBeta (..),
    betaBCIWLam,
    betaBCIWW,
    betaBCIWC,
    betaBCIWB,
    betaBCIWI,
    compileBCIWToBeta (..),
    rosserRhoLam,
    rosserI,
    rosserJ,
    iotaLam,

    -- * Hindley (1989) Condensed Detachment type inference on BetaTree
    inferBetaApp (..),
    inferBetaTree (..),
    substMaybeForm (..),
    substLinCtx (..),
    shiftMaybeForm (..),
    shiftLinCtx (..),

    -- * Typed System T combinators and stratified certificate tiers
    TTy (..),
    TTerm (..),
    natToTTerm (..),
    isZeroTag (..),
    formToTTy (..),
    htermToTTerm (..),
    eraseTTermToLam (..),
    natToScottBoolLam (..),
    CertTier (..),
    tierJoin (..),
    classifyHTerm (..),
) where

import DHCore.Dep.Comb.Lambda (LTerm (..))
import DHCore.Dep.Hilbert.Syntax (
    FSubst (..),
    Form (..),
    HTerm (..),
    PTerm (..),
    applyFSubst (..),
    condensedDetach (..),
    shiftForm (..),
    substP (..),
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [One-point combinator bases across the 4-corner lattice]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every corner of the substructural implicational lattice admits a pure-beta
one-point combinator basis (a single closed lambda term whose binary
self-applications generate the full basis up to exact pure-beta normal form,
without eta-conversion):

  * Linear @BCI@ (= 1): @beta_BCI = \f. f C B I@ (Fokker 1992, FAC
    4(6):776-780; Hindley 1989, TCS 64:97-105). Every leaf and every derived
    combinator tree (@B = beta beta@, @C = beta (beta (beta beta))@,
    @I = beta ((beta ((beta beta) (beta beta))) beta)@) is linearly typable
    and therefore untyped strongly normalizing.
  * Affine @BCK@ (<= 1): @beta_BCK = \f. f K* B C@ where @K* = \x y. y@.
    Every leaf and every derived combinator tree (@I@, @K@, @C@, @B@) is
    affinely typable and untyped strongly normalizing.
  * Relevant @BCIW@ (>= 1, Church lambda-I): @beta_BCIW = \f. f W I B C@
    (Turing-complete with zero @K@ weakening; @WN <=> SN@). We also include
    Rosser's (1935) classical lambda-I basis @rho = \f. f J I I@ where
    @J = \a b c d. a b (a d c)@ generates @I@ (6 leaves) and @J@ (7 leaves).
  * Intuitionistic / unrestricted @SK@ (>= 0): Barker's Iota
    @iota = \f. f S K@ (Barker 2001) remains the default certificate target.
    Unlike @beta_BCI@ and @beta_BCK@, @iota iota@ fails the occurs check and
    has no simple type ('iotaIotaUntypable' in "DHCore.Dep.Hilbert.LinearBasis").
-}

-- | Binary bit for prefix-free one-point tree codes and BLC streams.
data Bit
    = B0
    | B1
    deriving (Eq, Show)

-- | Binary application tree over a single combinator leaf.
data BetaTree
    = BLeaf
    | BApp BetaTree BetaTree
    deriving (Eq, Show)

-- | Node count of a 'BetaTree' (equals the bit length of 'encodeBetaBits').
sizeTree :: BetaTree -> Nat
sizeTree BLeaf = Succ Zero
sizeTree (BApp l r) = Succ (plus (sizeTree l) (sizeTree r))

-- | Prefix-free Polish bit-encoding of a 'BetaTree' (@1@ = leaf, @0@ = app).
encodeBetaAcc :: BetaTree -> List Bit -> List Bit
encodeBetaAcc BLeaf acc = B1 : acc
encodeBetaAcc (BApp l r) acc = B0 : encodeBetaAcc l (encodeBetaAcc r acc)

-- | Encode a 'BetaTree' to its prefix-free bit list.
encodeBetaBits :: BetaTree -> List Bit
encodeBetaBits t = encodeBetaAcc t []

-- | Combine decoded right subtree with an already decoded left subtree.
decodeBetaApp :: BetaTree -> Maybe (Tuple2 BetaTree (List Bit)) -> Maybe (Tuple2 BetaTree (List Bit))
decodeBetaApp _ Nothing = Nothing
decodeBetaApp l (Just (r, rest)) = Just (BApp l r, rest)

-- | Continue decoding an application node after decoding its left child.
decodeBetaStep :: Nat -> Maybe (Tuple2 BetaTree (List Bit)) -> Maybe (Tuple2 BetaTree (List Bit))
decodeBetaStep _ Nothing = Nothing
decodeBetaStep fuel (Just (l, rest)) = decodeBetaApp l (decodeBetaAt fuel rest)

-- | Fuel-bounded prefix decoder for 'BetaTree' bit streams (decreases strictly on @fuel@).
decodeBetaAt :: Nat -> List Bit -> Maybe (Tuple2 BetaTree (List Bit))
decodeBetaAt Zero _ = Nothing
decodeBetaAt (Succ _) [] = Nothing
decodeBetaAt (Succ _) (B1 : bs) = Just (BLeaf, bs)
decodeBetaAt (Succ k) (B0 : bs) = decodeBetaStep k (decodeBetaAt k bs)

-- | Accept a decoded 'BetaTree' only when the entire bit stream is consumed.
decodeBetaFinish :: Maybe (Tuple2 BetaTree (List Bit)) -> Maybe BetaTree
decodeBetaFinish (Just (t, [])) = Just t
decodeBetaFinish _ = Nothing

-- | Length of a bit list (provides exact decoding fuel).
lenBits :: List Bit -> Nat
lenBits [] = Zero
lenBits (_ : bs) = Succ (lenBits bs)

-- | Decode a complete bit list into a 'BetaTree'.
decodeBetaBits :: List Bit -> Maybe BetaTree
decodeBetaBits bs = decodeBetaFinish (decodeBetaAt (lenBits bs) bs)

-- | Expand a 'BetaTree' by placing @leaf@ at every 'BLeaf' node.
expandBetaTree :: PTerm -> BetaTree -> PTerm
expandBetaTree leaf BLeaf = leaf
expandBetaTree leaf (BApp l r) = PApp (expandBetaTree leaf l) (expandBetaTree leaf r)

--------------------------------------------------------------------------------
-- Path-directed pure-beta reducer (zero search, fast type-level evaluation)
--------------------------------------------------------------------------------

-- | Direct path to a single beta-redex inside a 'PTerm'.
data RedexPath
    = RHere
    | RLam RedexPath
    | RAppL RedexPath
    | RAppR RedexPath
    deriving (Eq, Show)

-- | Contract the single beta-redex located at @p@ (or return @t@ unchanged).
stepAt :: RedexPath -> PTerm -> PTerm
stepAt RHere (PApp (PLam b) a) = substP Zero a b
stepAt (RLam p) (PLam b) = PLam (stepAt p b)
stepAt (RAppL p) (PApp f a) = PApp (stepAt p f) a
stepAt (RAppR p) (PApp f a) = PApp f (stepAt p a)
stepAt _ t = t

-- | Execute a finite list of direct redex contractions in order.
stepsAt :: List RedexPath -> PTerm -> PTerm
stepsAt [] t = t
stepsAt (p : ps) t = stepsAt ps (stepAt p t)

-- | Named intermediate terms for compositional one-point basis proofs.
data InterComb
    = IC_bci_B_m0
    | IC_bci_bB
    | IC_bci_BB
    | IC_bci_bBB
    | IC_bci_bBBb
    | IC_bci_I_m0
    | IC_bck_2
    | IC_bck_2_m0
    | IC_bck_b2
    | IC_bck_22
    | IC_bck_K_m0
    | IC_bck_2b
    | IC_bck_2_2b
    | IC_bck_B_m0
    | IC_w_2
    | IC_w_2_m0
    | IC_w_b2
    | IC_w_b2_m0
    | IC_w_b2b
    | IC_w_b_b2b
    | IC_w_b_b2b_m0
    | IC_w_b_b2b_m1
    | IC_w_W_m0
    | IC_w_2b
    | IC_w_b_2b
    | IC_w_b_2b_m0
    | IC_w_b_2b_m1
    | IC_w_b_2b_b
    | IC_w_C_m0
    | IC_w_C_m1
    | IC_w_b2_2
    | IC_w_b2_2_b
    | IC_w_B_m0
    | IC_w_B_m1
    | IC_w_WB
    | IC_w_2_WB
    | IC_w_I_m0
    | IC_w_I_m1
    | IC_r_2
    | IC_r_2_m0
    | IC_r_22
    | IC_r_b22
    | IC_r_b2
    | IC_r_bb2
    | IC_r_bb2b
    | IC_r_b_bb2b
    | IC_r_b_bb2b_m0
    deriving (Eq, Show)

interPTerm :: InterComb -> PTerm
interPTerm IC_bci_B_m0 = (PApp (PLam (PLam (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PApp (PVar (Succ Zero)) (PVar Zero))))) (PLam (PVar Zero)))
interPTerm IC_bci_bB = (PLam (PLam (PApp (PVar Zero) (PVar (Succ Zero)))))
interPTerm IC_bci_BB = (PLam (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero)))) (PApp (PVar (Succ Zero)) (PVar Zero)))))))
interPTerm IC_bci_bBB = (PLam (PLam (PLam (PApp (PVar (Succ Zero)) (PApp (PVar (Succ (Succ Zero))) (PVar Zero))))))
interPTerm IC_bci_bBBb = (PLam (PLam (PApp (PVar (Succ Zero)) (PApp (PApp (PApp (PVar Zero) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PVar Zero))))))
interPTerm IC_bci_I_m0 = (PLam (PApp (PLam (PApp (PApp (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PLam (PVar Zero))) (PVar Zero)) (PVar (Succ Zero)))) (PLam (PVar Zero))))
interPTerm IC_bck_2 = (PLam (PLam (PLam (PLam (PApp (PApp (PApp (PVar (Succ (Succ Zero))) (PVar (Succ (Succ (Succ Zero))))) (PVar Zero)) (PVar (Succ Zero)))))))
interPTerm IC_bck_2_m0 = (PLam (PLam (PApp (PLam (PApp (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))) (PApp (PVar (Succ Zero)) (PVar Zero)))) (PVar (Succ Zero)))))
interPTerm IC_bck_b2 = (PLam (PLam (PVar Zero)))
interPTerm IC_bck_22 = (PLam (PLam (PLam (PApp (PApp (PApp (PVar (Succ (Succ Zero))) (PLam (PLam (PLam (PLam (PApp (PApp (PApp (PVar (Succ (Succ Zero))) (PVar (Succ (Succ (Succ Zero))))) (PVar Zero)) (PVar (Succ Zero)))))))) (PVar Zero)) (PVar (Succ Zero))))))
interPTerm IC_bck_K_m0 = (PLam (PLam (PApp (PLam (PVar Zero)) (PVar (Succ Zero)))))
interPTerm IC_bck_2b = (PLam (PLam (PLam (PApp (PApp (PApp (PVar (Succ (Succ Zero))) (PLam (PApp (PApp (PApp (PVar Zero) (PLam (PLam (PVar Zero)))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))))) (PVar Zero)) (PVar (Succ Zero))))))
interPTerm IC_bck_2_2b = (PLam (PLam (PLam (PApp (PApp (PApp (PVar (Succ (Succ Zero))) (PLam (PLam (PLam (PApp (PApp (PApp (PVar (Succ (Succ Zero))) (PLam (PApp (PApp (PApp (PVar Zero) (PLam (PLam (PVar Zero)))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))))) (PVar Zero)) (PVar (Succ Zero))))))) (PVar Zero)) (PVar (Succ Zero))))))
interPTerm IC_bck_B_m0 = (PLam (PLam (PApp (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PVar (Succ Zero))) (PVar Zero))))
interPTerm IC_w_2 = (PLam (PLam (PApp (PVar (Succ Zero)) (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))))
interPTerm IC_w_2_m0 = (PApp (PApp (PApp (PLam (PLam (PApp (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))) (PApp (PVar (Succ Zero)) (PVar Zero))))) (PLam (PVar Zero))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))))
interPTerm IC_w_b2 = (PLam (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PApp (PVar (Succ (Succ Zero))) (PVar (Succ Zero))))))))
interPTerm IC_w_b2_m0 = (PLam (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PApp (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))) (PVar Zero))))
interPTerm IC_w_b2b = (PLam (PLam (PLam (PApp (PApp (PApp (PApp (PApp (PVar Zero) (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero))))) (PLam (PVar Zero))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PApp (PVar (Succ (Succ Zero))) (PVar (Succ Zero)))))))
interPTerm IC_w_b_b2b = (PLam (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar (Succ (Succ Zero)))))))
interPTerm IC_w_b_b2b_m0 = (PApp (PApp (PApp (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PApp (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))) (PLam (PVar Zero)))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))))
interPTerm IC_w_b_b2b_m1 = (PLam (PApp (PApp (PApp (PLam (PVar Zero)) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PVar Zero)))
interPTerm IC_w_W_m0 = (PLam (PLam (PApp (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))) (PVar Zero))))
interPTerm IC_w_2b = (PLam (PApp (PApp (PApp (PApp (PVar Zero) (PLam (PVar Zero))) (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero))))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))))
interPTerm IC_w_b_2b = (PLam (PLam (PLam (PLam (PApp (PApp (PApp (PVar (Succ (Succ Zero))) (PVar (Succ (Succ (Succ Zero))))) (PVar Zero)) (PVar (Succ Zero)))))))
interPTerm IC_w_b_2b_m0 = (PApp (PApp (PApp (PApp (PApp (PLam (PLam (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PApp (PVar (Succ Zero)) (PVar Zero))))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PLam (PVar Zero))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))))
interPTerm IC_w_b_2b_m1 = (PLam (PLam (PApp (PApp (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PVar Zero)) (PVar (Succ Zero)))))
interPTerm IC_w_b_2b_b = (PLam (PLam (PLam (PApp (PApp (PApp (PVar (Succ (Succ Zero))) (PLam (PApp (PApp (PApp (PApp (PVar Zero) (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero))))) (PLam (PVar Zero))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))))) (PVar Zero)) (PVar (Succ Zero))))))
interPTerm IC_w_C_m0 = (PApp (PApp (PApp (PApp (PApp (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))) (PApp (PLam (PVar Zero)) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PVar Zero))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))))
interPTerm IC_w_C_m1 = (PApp (PApp (PLam (PLam (PApp (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PVar Zero)) (PVar (Succ Zero))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PLam (PVar Zero)))
interPTerm IC_w_b2_2 = (PLam (PLam (PLam (PApp (PVar Zero) (PLam (PLam (PApp (PApp (PApp (PVar (Succ (Succ (Succ (Succ Zero))))) (PVar (Succ (Succ (Succ Zero))))) (PVar Zero)) (PVar (Succ Zero)))))))))
interPTerm IC_w_b2_2_b = (PLam (PLam (PApp (PVar Zero) (PLam (PLam (PApp (PApp (PApp (PApp (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero))))) (PLam (PVar Zero))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PVar Zero)) (PVar (Succ Zero))))))))
interPTerm IC_w_B_m0 = (PApp (PApp (PApp (PApp (PApp (PApp (PLam (PVar Zero)) (PLam (PVar Zero))) (PLam (PVar Zero))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))) (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))))
interPTerm IC_w_B_m1 = (PLam (PLam (PApp (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PVar (Succ Zero))) (PVar Zero))))
interPTerm IC_w_WB = (PLam (PLam (PApp (PVar (Succ Zero)) (PApp (PVar (Succ Zero)) (PVar Zero)))))
interPTerm IC_w_2_WB = (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PLam (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ (Succ Zero)))))))))
interPTerm IC_w_I_m0 = (PApp (PApp (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))) (PApp (PLam (PApp (PApp (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))) (PVar Zero)) (PLam (PVar Zero)))) (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))))) (PLam (PVar Zero)))
interPTerm IC_w_I_m1 = (PApp (PLam (PVar Zero)) (PLam (PVar Zero)))
interPTerm IC_r_2 = (PLam (PLam (PApp (PVar Zero) (PApp (PVar (Succ Zero)) (PLam (PVar Zero))))))
interPTerm IC_r_2_m0 = (PLam (PApp (PApp (PApp (PLam (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero)))) (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero)))))))) (PLam (PVar Zero))) (PLam (PVar Zero))) (PApp (PApp (PLam (PVar Zero)) (PVar Zero)) (PLam (PVar Zero)))))
interPTerm IC_r_22 = (PLam (PApp (PVar Zero) (PLam (PApp (PVar Zero) (PLam (PVar Zero))))))
interPTerm IC_r_b22 = (PLam (PApp (PApp (PVar Zero) (PLam (PVar Zero))) (PLam (PVar Zero))))
interPTerm IC_r_b2 = (PLam (PLam (PApp (PVar Zero) (PVar (Succ Zero)))))
interPTerm IC_r_bb2 = (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar Zero) (PVar (Succ Zero)))))))
interPTerm IC_r_bb2b = (PLam (PLam (PApp (PApp (PApp (PApp (PVar Zero) (PVar (Succ Zero))) (PLam (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero)))) (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero))))))))) (PLam (PVar Zero))) (PLam (PVar Zero)))))
interPTerm IC_r_b_bb2b = (PLam (PLam (PLam (PApp (PVar Zero) (PApp (PVar (Succ Zero)) (PVar (Succ (Succ Zero))))))))
interPTerm IC_r_b_bb2b_m0 = (PLam (PLam (PApp (PApp (PLam (PVar Zero)) (PApp (PApp (PLam (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero)))) (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero)))))))) (PLam (PVar Zero))) (PLam (PVar Zero)))) (PApp (PApp (PLam (PVar Zero)) (PVar Zero)) (PVar (Succ Zero))))))

--------------------------------------------------------------------------------
-- One-point bases across the 4-corner substructural lattice
--------------------------------------------------------------------------------

-- | Selector for single-combinator one-point bases across the 4-corner lattice.
data BasisKind
    = BasisBCI
    | BasisBCK
    | BasisBCIW
    | BasisRosser
    | BasisIota
    deriving (Eq, Show)

-- | Selector for standard pure lambda combinators with compiled source tables.
data CombName
    = CN_I
    | CN_K
    | CN_KStar
    | CN_B
    | CN_C
    | CN_W
    | CN_J
    | CN_S
    deriving (Eq, Show)

-- | Selector for derived one-point combinator trees with compiled source tables.
data BasisComb
    = BC_BCI_B
    | BC_BCI_C
    | BC_BCI_I
    | BC_BCK_I
    | BC_BCK_K
    | BC_BCK_C
    | BC_BCK_B
    | BC_BCIW_W
    | BC_BCIW_C
    | BC_BCIW_B
    | BC_BCIW_I
    | BC_Rosser_I
    | BC_Rosser_J
    deriving (Eq, Show)

-- | Pure lambda definition of each standard combinator (1-arg for SourceTable).
combPTerm :: CombName -> PTerm
combPTerm CN_I = PLam (PVar Zero)
combPTerm CN_K = PLam (PLam (PVar (Succ Zero)))
combPTerm CN_KStar = PLam (PLam (PVar Zero))
combPTerm CN_B = PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))
combPTerm CN_C = PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))
combPTerm CN_W = PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))
combPTerm CN_J =
    PLam
        ( PLam
            ( PLam
                ( PLam
                    ( PApp
                        (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero))))
                        (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero)))
                    )
                )
            )
        )
combPTerm CN_S =
    PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PApp (PVar (Succ Zero)) (PVar Zero)))))

-- | Pure lambda definition of each one-point basis leaf (1-arg for SourceTable).
basisLeaf :: BasisKind -> PTerm
basisLeaf BasisBCI =
    PLam
        ( PApp
            ( PApp
                ( PApp
                    (PVar Zero)
                    (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))
                )
                (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))
            )
            (PLam (PVar Zero))
        )
basisLeaf BasisBCK =
    PLam
        ( PApp
            ( PApp
                ( PApp
                    (PVar Zero)
                    (PLam (PLam (PVar Zero)))
                )
                (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))
            )
            (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))
        )
basisLeaf BasisBCIW =
    PLam
        ( PApp
            ( PApp
                ( PApp
                    ( PApp
                        (PVar Zero)
                        (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero))))
                    )
                    (PLam (PVar Zero))
                )
                (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))))))
            )
            (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))))))
        )
basisLeaf BasisRosser =
    PLam
        ( PApp
            ( PApp
                ( PApp
                    (PVar Zero)
                    ( PLam
                        ( PLam
                            ( PLam
                                ( PLam
                                    ( PApp
                                        (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero))))
                                        (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero)))
                                    )
                                )
                            )
                        )
                    )
                )
                (PLam (PVar Zero))
            )
            (PLam (PVar Zero))
        )
basisLeaf BasisIota =
    PLam
        ( PApp
            ( PApp
                (PVar Zero)
                (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PApp (PVar (Succ Zero)) (PVar Zero))))))
            )
            (PLam (PLam (PVar (Succ Zero))))
        )

-- | Binary tree of each derived one-point combinator (1-arg for SourceTable).
basisCombTree :: BasisComb -> BetaTree
basisCombTree BC_BCI_B = BApp BLeaf BLeaf
basisCombTree BC_BCI_C = BApp BLeaf (BApp BLeaf (BApp BLeaf BLeaf))
basisCombTree BC_BCI_I = BApp BLeaf (BApp (BApp BLeaf (BApp (BApp BLeaf BLeaf) (BApp BLeaf BLeaf))) BLeaf)
basisCombTree BC_BCK_I = BApp (BApp BLeaf (BApp BLeaf BLeaf)) BLeaf
basisCombTree BC_BCK_K = BApp (BApp (BApp BLeaf BLeaf) (BApp BLeaf BLeaf)) BLeaf
basisCombTree BC_BCK_C = BApp BLeaf (BApp (BApp BLeaf (BApp BLeaf BLeaf)) BLeaf)
basisCombTree BC_BCK_B = BApp (BApp (BApp BLeaf BLeaf) (BApp (BApp BLeaf BLeaf) BLeaf)) BLeaf
basisCombTree BC_BCIW_W = BApp BLeaf (BApp BLeaf (BApp (BApp BLeaf (BApp BLeaf BLeaf)) BLeaf))
basisCombTree BC_BCIW_C = BApp BLeaf (BApp (BApp BLeaf (BApp (BApp BLeaf BLeaf) BLeaf)) BLeaf)
basisCombTree BC_BCIW_B = BApp BLeaf (BApp (BApp (BApp BLeaf (BApp BLeaf BLeaf)) (BApp BLeaf BLeaf)) BLeaf)
basisCombTree BC_BCIW_I =
    BApp
        BLeaf
        ( BApp
            (BApp BLeaf BLeaf)
            ( BApp
                (BApp BLeaf (BApp BLeaf (BApp (BApp BLeaf (BApp BLeaf BLeaf)) BLeaf)))
                (BApp BLeaf (BApp (BApp (BApp BLeaf (BApp BLeaf BLeaf)) (BApp BLeaf BLeaf)) BLeaf))
            )
        )
basisCombTree BC_Rosser_I = BApp BLeaf (BApp BLeaf (BApp (BApp BLeaf BLeaf) (BApp BLeaf BLeaf)))
basisCombTree BC_Rosser_J = BApp BLeaf (BApp BLeaf (BApp (BApp BLeaf (BApp BLeaf (BApp BLeaf BLeaf))) BLeaf))

-- | Principal simple type scheme of @beta_BCI@ and @beta_BCK@ (1-arg for SourceTable).
basisScheme :: BasisKind -> Form
basisScheme BasisBCI =
    FArr
        ( FArr
            (FArr (FArr (FAtom Zero) (FArr (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero))))) (FArr (FAtom (Succ Zero)) (FArr (FAtom Zero) (FAtom (Succ (Succ Zero))))))
            ( FArr
                (FArr (FArr (FAtom (Succ (Succ (Succ (Succ Zero))))) (FAtom (Succ (Succ (Succ (Succ (Succ Zero))))))) (FArr (FArr (FAtom (Succ (Succ (Succ Zero)))) (FAtom (Succ (Succ (Succ (Succ Zero)))))) (FArr (FAtom (Succ (Succ (Succ Zero)))) (FAtom (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                ( FArr
                    (FArr (FAtom (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (FAtom (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                    (FAtom (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
                )
            )
        )
        (FAtom (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
basisScheme BasisBCK =
    FArr
        ( FArr
            (FArr (FAtom Zero) (FArr (FAtom (Succ Zero)) (FAtom (Succ Zero))))
            ( FArr
                (FArr (FArr (FAtom (Succ (Succ (Succ Zero)))) (FAtom (Succ (Succ (Succ (Succ Zero)))))) (FArr (FArr (FAtom (Succ (Succ Zero))) (FAtom (Succ (Succ (Succ Zero))))) (FArr (FAtom (Succ (Succ Zero))) (FAtom (Succ (Succ (Succ (Succ Zero))))))))
                ( FArr
                    (FArr (FArr (FAtom (Succ (Succ (Succ (Succ (Succ Zero)))))) (FArr (FAtom (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (FAtom (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (FArr (FAtom (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (FArr (FAtom (Succ (Succ (Succ (Succ (Succ Zero)))))) (FAtom (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
                    (FAtom (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                )
            )
        )
        (FAtom (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
basisScheme _ = FArr (FAtom Zero) (FAtom Zero)

-- | Linear @BCI@ one-point basis @beta_BCI = \f. f C B I@.
betaBCILam :: PTerm
betaBCILam = basisLeaf BasisBCI

-- | @B = beta_BCI beta_BCI@ (2 leaves).
betaBCIB :: BetaTree
betaBCIB = basisCombTree BC_BCI_B

-- | @C = beta_BCI (beta_BCI (beta_BCI beta_BCI))@ (4 leaves).
betaBCIC :: BetaTree
betaBCIC = basisCombTree BC_BCI_C

-- | @I = beta_BCI ((beta_BCI ((beta_BCI beta_BCI) (beta_BCI beta_BCI))) beta_BCI)@ (7 leaves).
betaBCII :: BetaTree
betaBCII = basisCombTree BC_BCI_I

-- | Principal linear type scheme of @beta_BCI@ with fresh atom variables @0..7@.
betaBCIScheme :: Form
betaBCIScheme = basisScheme BasisBCI

-- | Compile a closed @BCI@ Hilbert proof term to a @beta_BCI@ binary tree.
compileBCIToBeta :: HTerm -> BetaTree
compileBCIToBeta HB = BApp BLeaf BLeaf
compileBCIToBeta HC = BApp BLeaf (BApp BLeaf (BApp BLeaf BLeaf))
compileBCIToBeta HI = BApp BLeaf (BApp (BApp BLeaf (BApp (BApp BLeaf BLeaf) (BApp BLeaf BLeaf))) BLeaf)
compileBCIToBeta (HApp f a) = BApp (compileBCIToBeta f) (compileBCIToBeta a)
compileBCIToBeta _ = BLeaf

-- | Affine @BCK@ one-point basis @beta_BCK = \f. f K* B C@ where @K* = \x y. y@.
betaBCKLam :: PTerm
betaBCKLam = basisLeaf BasisBCK

-- | @I = (beta_BCK (beta_BCK beta_BCK)) beta_BCK@ (4 leaves).
betaBCKI :: BetaTree
betaBCKI = basisCombTree BC_BCK_I

-- | @K = ((beta_BCK beta_BCK) (beta_BCK beta_BCK)) beta_BCK@ (5 leaves).
betaBCKK :: BetaTree
betaBCKK = basisCombTree BC_BCK_K

-- | @C = beta_BCK ((beta_BCK (beta_BCK beta_BCK)) beta_BCK)@ (5 leaves).
betaBCKC :: BetaTree
betaBCKC = basisCombTree BC_BCK_C

-- | @B = ((beta_BCK beta_BCK) ((beta_BCK beta_BCK) beta_BCK)) beta_BCK@ (6 leaves).
betaBCKB :: BetaTree
betaBCKB = basisCombTree BC_BCK_B

-- | Principal affine type scheme of @beta_BCK@ with fresh atom variables @0..8@.
betaBCKScheme :: Form
betaBCKScheme = basisScheme BasisBCK

-- | Compile a closed @BCK@ Hilbert proof term to a @beta_BCK@ binary tree.
compileBCKToBeta :: HTerm -> BetaTree
compileBCKToBeta HB = BApp (BApp (BApp BLeaf BLeaf) (BApp (BApp BLeaf BLeaf) BLeaf)) BLeaf
compileBCKToBeta HC = BApp BLeaf (BApp (BApp BLeaf (BApp BLeaf BLeaf)) BLeaf)
compileBCKToBeta HK = BApp (BApp (BApp BLeaf BLeaf) (BApp BLeaf BLeaf)) BLeaf
compileBCKToBeta HI = BApp (BApp BLeaf (BApp BLeaf BLeaf)) BLeaf
compileBCKToBeta (HApp f a) = BApp (compileBCKToBeta f) (compileBCKToBeta a)
compileBCKToBeta _ = BLeaf

-- | Relevant @BCIW@ (Church lambda-I) one-point basis @beta_BCIW = \f. f W I B C@.
betaBCIWLam :: PTerm
betaBCIWLam = basisLeaf BasisBCIW

-- | @W = beta_BCIW (beta_BCIW ((beta_BCIW (beta_BCIW beta_BCIW)) beta_BCIW))@ (6 leaves).
betaBCIWW :: BetaTree
betaBCIWW = basisCombTree BC_BCIW_W

-- | @C = beta_BCIW ((beta_BCIW ((beta_BCIW beta_BCIW) beta_BCIW)) beta_BCIW)@ (6 leaves).
betaBCIWC :: BetaTree
betaBCIWC = basisCombTree BC_BCIW_C

-- | @B = beta_BCIW (((beta_BCIW (beta_BCIW beta_BCIW)) (beta_BCIW beta_BCIW)) beta_BCIW)@ (7 leaves).
betaBCIWB :: BetaTree
betaBCIWB = basisCombTree BC_BCIW_B

-- | @I = beta_BCIW ((beta_BCIW beta_BCIW) (W B))@ (16 leaves expanded).
betaBCIWI :: BetaTree
betaBCIWI = basisCombTree BC_BCIW_I

-- | Compile a closed @BCIW@ Hilbert proof term to a @beta_BCIW@ binary tree.
compileBCIWToBeta :: HTerm -> BetaTree
compileBCIWToBeta HB = BApp BLeaf (BApp (BApp (BApp BLeaf (BApp BLeaf BLeaf)) (BApp BLeaf BLeaf)) BLeaf)
compileBCIWToBeta HC = BApp BLeaf (BApp (BApp BLeaf (BApp (BApp BLeaf BLeaf) BLeaf)) BLeaf)
compileBCIWToBeta HW = BApp BLeaf (BApp BLeaf (BApp (BApp BLeaf (BApp BLeaf BLeaf)) BLeaf))
compileBCIWToBeta HI =
    BApp
        BLeaf
        ( BApp
            (BApp BLeaf BLeaf)
            ( BApp
                (BApp BLeaf (BApp BLeaf (BApp (BApp BLeaf (BApp BLeaf BLeaf)) BLeaf)))
                (BApp BLeaf (BApp (BApp (BApp BLeaf (BApp BLeaf BLeaf)) (BApp BLeaf BLeaf)) BLeaf))
            )
        )
compileBCIWToBeta (HApp f a) = BApp (compileBCIWToBeta f) (compileBCIWToBeta a)
compileBCIWToBeta _ = BLeaf

-- | Rosser's (1935) classical lambda-I one-point basis @rho = \f. f J I I@.
rosserRhoLam :: PTerm
rosserRhoLam = basisLeaf BasisRosser

-- | @I = rho (rho ((rho rho) (rho rho)))@ (6 leaves).
rosserI :: BetaTree
rosserI = basisCombTree BC_Rosser_I

-- | @J = rho (rho ((rho (rho (rho rho))) rho))@ (7 leaves).
rosserJ :: BetaTree
rosserJ = basisCombTree BC_Rosser_J

-- | Barker's (2001) Iota lambda term @iota = \f. f S K@ (for untypability contrast).
iotaLam :: PTerm
iotaLam = basisLeaf BasisIota

--------------------------------------------------------------------------------
-- Hindley (1989) Condensed Detachment type inference on BetaTree
--------------------------------------------------------------------------------

-- | Apply Condensed Detachment to two optional inferred subtree types.
inferBetaApp :: Maybe Form -> Maybe Form -> Maybe Form
inferBetaApp (Just maj) (Just minF) = condensedDetach maj minF
inferBetaApp _ _ = Nothing

{- | Compute the principal simple type of a 'BetaTree' from its leaf type scheme
by iterating Hindley-Meredith Condensed Detachment (Hindley 1989).
-}
inferBetaTree :: Form -> BetaTree -> Maybe Form
inferBetaTree leafTy BLeaf = Just leafTy
inferBetaTree leafTy (BApp l r) = inferBetaApp (inferBetaTree leafTy l) (inferBetaTree leafTy r)

-- | Apply a formula substitution inside an optional linear context slot.
substMaybeForm :: FSubst -> Maybe Form -> Maybe Form
substMaybeForm _ Nothing = Nothing
substMaybeForm s (Just a) = Just (applyFSubst s a)

-- | Apply a formula substitution across a linear/affine context.
substLinCtx :: FSubst -> List (Maybe Form) -> List (Maybe Form)
substLinCtx _ [] = []
substLinCtx s (m : g) = substMaybeForm s m : substLinCtx s g

-- | Shift formula atoms inside an optional linear context slot.
shiftMaybeForm :: Nat -> Maybe Form -> Maybe Form
shiftMaybeForm _ Nothing = Nothing
shiftMaybeForm k (Just a) = Just (shiftForm k a)

-- | Shift formula atoms across a linear/affine context.
shiftLinCtx :: Nat -> List (Maybe Form) -> List (Maybe Form)
shiftLinCtx _ [] = []
shiftLinCtx k (m : g) = shiftMaybeForm k m : shiftLinCtx k g

--------------------------------------------------------------------------------
-- Gödel System T combinator syntax and stratified certificate tiers
--------------------------------------------------------------------------------

-- | Simple types of Gödel's System T (@Nat@ and function arrows).
data TTy
    = TNat
    | TArr TTy TTy
    deriving (Eq, Show)

-- | Strongly-normalizing System T combinator terms (no general fixpoint @Y@).
data TTerm
    = TS
    | TK
    | TZ
    | TSucc
    | TRec
    | TApp TTerm TTerm
    deriving (Eq, Show)

-- | Encode a Peano 'Nat' as a canonical System T numeral term.
natToTTerm :: Nat -> TTerm
natToTTerm Zero = TZ
natToTTerm (Succ n) = TApp TSucc (natToTTerm n)

-- | Map a Peano 'Nat' to its zero/nonzero probe index (@0 -> 0@, @Succ _ -> 1@).
isZeroTag :: Nat -> Nat
isZeroTag Zero = Zero
isZeroTag (Succ _) = Succ Zero

-- | Interpret every implicational formula as a System T type (atoms -> 'TNat').
formToTTy :: Form -> TTy
formToTTy (FAtom _) = TNat
formToTTy (FArr a b) = TArr (formToTTy a) (formToTTy b)

-- | Embed a closed @SK@ Hilbert proof term into System T combinators.
htermToTTerm :: HTerm -> TTerm
htermToTTerm HS = TS
htermToTTerm HK = TK
htermToTTerm HI = TApp (TApp TS TK) TK
htermToTTerm HB = TApp (TApp TS (TApp TK TS)) TK
htermToTTerm HC = TApp (TApp TS (TApp (TApp TS (TApp TK (TApp (TApp TS (TApp TK TS)) TK))) TS)) (TApp TK TK)
htermToTTerm HW = TApp (TApp TS TS) (TApp TK (TApp (TApp TS TK) TK))
htermToTTerm (HApp f a) = TApp (htermToTTerm f) (htermToTTerm a)
htermToTTerm (HVar _) = TApp (TApp TS TK) TK

{- | Erase a System T combinator term into a Scott-encoded 'LTerm' for lowering
through the verified MicroHs and Barker Iota backend. Only 'TRec' uses 'LY'.
-}
eraseTTermToLam :: TTerm -> LTerm
eraseTTermToLam TS =
    LLam (LLam (LLam (LApp (LApp (LVar (Succ (Succ Zero))) (LVar Zero)) (LApp (LVar (Succ Zero)) (LVar Zero)))))
eraseTTermToLam TK = LLam (LLam (LVar (Succ Zero)))
eraseTTermToLam TZ = LLam (LLam (LVar (Succ Zero)))
eraseTTermToLam TSucc = LLam (LLam (LLam (LApp (LVar Zero) (LVar (Succ (Succ Zero))))))
eraseTTermToLam TRec =
    LApp
        LY
        ( LLam
            ( LLam
                ( LLam
                    ( LLam
                        ( LApp
                            (LApp (LVar Zero) (LVar (Succ (Succ Zero))))
                            ( LLam
                                ( LApp
                                    (LApp (LVar (Succ (Succ Zero))) (LVar Zero))
                                    ( LApp
                                        (LApp (LApp (LVar (Succ (Succ (Succ (Succ Zero))))) (LVar (Succ (Succ (Succ Zero))))) (LVar (Succ (Succ Zero))))
                                        (LVar Zero)
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
eraseTTermToLam (TApp f a) = LApp (eraseTTermToLam f) (eraseTTermToLam a)

-- | Map a Scott-encoded System T numeral to a Scott boolean (@True@ iff @0@, @False@ iff @> 0@).
natToScottBoolLam :: TTerm -> LTerm
natToScottBoolLam e =
    LApp
        (LApp (eraseTTermToLam e) (LLam (LLam (LVar (Succ Zero)))))
        (LLam (LLam (LLam (LVar Zero))))

{- | Stratified certificate tier across the substructural and termination
hierarchy for mix-and-match per-binding lowering.
-}
data CertTier
    = CTierBCI
    | CTierBCK
    | CTierSystemT
    | CTierBCIW
    | CTierSK
    deriving (Eq, Show)

-- | Join two certificate tiers in the inclusion lattice (@BCI < BCK, BCIW < SK@).
tierJoin :: CertTier -> CertTier -> CertTier
tierJoin CTierBCI t = t
tierJoin t CTierBCI = t
tierJoin CTierBCK CTierBCK = CTierBCK
tierJoin CTierBCK CTierSystemT = CTierSystemT
tierJoin CTierSystemT CTierBCK = CTierSystemT
tierJoin CTierSystemT CTierSystemT = CTierSystemT
tierJoin CTierBCIW CTierBCIW = CTierBCIW
tierJoin _ _ = CTierSK

-- | Classify a closed 'HTerm' into the strongest substructural tier it inhabits.
classifyHTerm :: HTerm -> CertTier
classifyHTerm HB = CTierBCI
classifyHTerm HC = CTierBCI
classifyHTerm HI = CTierBCI
classifyHTerm HK = CTierBCK
classifyHTerm HW = CTierBCIW
classifyHTerm HS = CTierSK
classifyHTerm (HVar _) = CTierBCI
classifyHTerm (HApp f a) = tierJoin (classifyHTerm f) (classifyHTerm a)
