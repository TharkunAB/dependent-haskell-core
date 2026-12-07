{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and source-table functions for the 4-corner
single-combinator one-point bases (linear @zeta = \f. f C B I@ for @BCI@,
affine @kappa = \f. f K* B C@ for @BCK@, Rosser @rho = \f. f J I I@ for
relevant @BCIW@ / @{I, J}@, and default Barker @iota = \f. f S K@ for
@BCIWK@ / @{S, K}@), normal-order pure-beta evaluation on 'PTerm', Hindley
Condensed Detachment inference on one-point trees, and strongly-normalizing
System T combinators ("DHCore.Dep.Hilbert.SystemT").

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

    -- * One-point combinator bases across the 4-corner square (zeta, kappa, rho, iota)
    BasisKind (..),
    CombName (..),
    RhoPrim (..),
    RhoR (..),
    RhoCB (..),
    rhoPrimTree (..),
    rhoRTree (..),
    rhoCBTree (..),
    BasisComb (..),
    basisLeaf (..),
    combPTerm (..),
    basisCombTree (..),
    basisScheme (..),
    zetaLam,
    zetaB,
    zetaC,
    zetaI,
    zetaScheme,
    compileBCIToZeta (..),
    kappaLam,
    kappaI,
    kappaK,
    kappaC,
    kappaB,
    kappaScheme,
    compileBCKToKappa (..),
    rhoLam,
    rhoT,
    rhoQ,
    rhoI,
    rhoJ,
    rhoR,
    rhoC,
    rhoB,
    rhoW,
    compileBCIWToRho (..),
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
Every corner of the substructural implicational lattice has one canonical
pure-beta one-point combinator basis (a single closed lambda term whose binary
self-applications generate the full basis up to exact pure-beta normal form,
without eta-conversion):

  * Linear @BCI@ (= 1, zero structural rules): @zeta = \f. f C B I@
    (Fokker 1992, FAC 4(6):776-780; Hindley 1989, TCS 64:97-105). Every leaf
    and derived tree (@B = zeta zeta@, @C = zeta (zeta (zeta zeta))@,
    @I = zeta ((zeta ((zeta zeta) (zeta zeta))) zeta)@) is linearly typable
    and untyped strongly normalizing.
  * Affine @BCK@ (<= 1, adds weakening @K@): @kappa = \f. f K* B C@ where
    @K* = \x y. y@. Every leaf and derived tree (@I@, @K@, @C@, @B@) is
    affinely typable and untyped strongly normalizing.
  * Relevant @BCIW@ / @{I, J}@ (>= 1, adds contraction @W@, Church lambda-I):
    Rosser's (1935, Ann. Math. 36(1):127-150) @rho = \f. f J I I@ where
    @J = \a b c d. a b (a d c)@ and @{I, J}@ generates the exact same lambda-I
    algebra as @{B, C, I, W}@ (zero @K@ weakening, Turing-complete,
    @WN <=> SN@): @T = rho (rho rho)@ (3 leaves), @Q = rho (rho (rho rho))@
    (4), @I@ (6), @J@ (7), @R = J T@ (10), @C = R R R@ (30),
    @B = R (Q T) (J R)@ (34), and @W = B (R T) (B (R I) (C (B J T)))@.
  * Intuitionistic / unrestricted @BCIWK@ / @{S, K}@ (>= 0, @BCKW = SK@):
    Barker's Iota @iota = \f. f S K@ (Barker 2001) remains the default
    certificate target everywhere. Unlike @zeta@ and @kappa@, @iota iota@
    fails the occurs check and has no simple type ('iotaIotaUntypable' in
    "DHCore.Dep.Hilbert.LinearBasis").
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
    | IC_r_2
    | IC_r_2_m0
    | IC_r_22
    | IC_r_b22
    | IC_r_b2
    | IC_r_bb2
    | IC_r_bb2b
    | IC_r_b_bb2b
    | IC_r_b_bb2b_m0
    | IC_r_R
    | IC_r_B_m0
    | IC_r_W_m0
    | IC_r_W_m1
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
interPTerm IC_r_2 = (PLam (PLam (PApp (PVar Zero) (PApp (PVar (Succ Zero)) (PLam (PVar Zero))))))
interPTerm IC_r_2_m0 = (PLam (PApp (PApp (PApp (PLam (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero)))) (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero)))))))) (PLam (PVar Zero))) (PLam (PVar Zero))) (PApp (PApp (PLam (PVar Zero)) (PVar Zero)) (PLam (PVar Zero)))))
interPTerm IC_r_22 = (PLam (PApp (PVar Zero) (PLam (PApp (PVar Zero) (PLam (PVar Zero))))))
interPTerm IC_r_b22 = (PLam (PApp (PApp (PVar Zero) (PLam (PVar Zero))) (PLam (PVar Zero))))
interPTerm IC_r_b2 = (PLam (PLam (PApp (PVar Zero) (PVar (Succ Zero)))))
interPTerm IC_r_bb2 = (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar Zero) (PVar (Succ Zero)))))))
interPTerm IC_r_bb2b = (PLam (PLam (PApp (PApp (PApp (PApp (PVar Zero) (PVar (Succ Zero))) (PLam (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero)))) (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero))))))))) (PLam (PVar Zero))) (PLam (PVar Zero)))))
interPTerm IC_r_b_bb2b = (PLam (PLam (PLam (PApp (PVar Zero) (PApp (PVar (Succ Zero)) (PVar (Succ (Succ Zero))))))))
interPTerm IC_r_b_bb2b_m0 = (PLam (PLam (PApp (PApp (PLam (PVar Zero)) (PApp (PApp (PLam (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero)))) (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero)))))))) (PLam (PVar Zero))) (PLam (PVar Zero)))) (PApp (PApp (PLam (PVar Zero)) (PVar Zero)) (PVar (Succ Zero))))))
interPTerm IC_r_R = (PLam (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar (Succ (Succ Zero)))))))
interPTerm IC_r_B_m0 = (PLam (PLam (PLam (PApp (PApp (PApp (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar Zero) (PVar (Succ Zero))))))) (PLam (PLam (PApp (PVar Zero) (PVar (Succ Zero)))))) (PVar Zero)) (PVar (Succ Zero))) (PVar (Succ (Succ Zero)))))))
interPTerm IC_r_W_m0 = (PLam (PLam (PApp (PApp (PApp (PApp (PApp (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))) (PApp (PApp (PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PLam (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero)))) (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero))))))))) (PLam (PLam (PApp (PVar Zero) (PVar (Succ Zero))))))) (PVar (Succ Zero))) (PVar Zero)) (PLam (PVar Zero))) (PLam (PLam (PApp (PVar Zero) (PVar (Succ Zero))))))))
interPTerm IC_r_W_m1 = (PLam (PLam (PApp (PApp (PApp (PLam (PLam (PApp (PVar Zero) (PVar (Succ Zero))))) (PVar Zero)) (PVar (Succ Zero))) (PApp (PApp (PApp (PLam (PLam (PApp (PVar Zero) (PVar (Succ Zero))))) (PVar Zero)) (PLam (PLam (PApp (PVar Zero) (PVar (Succ Zero)))))) (PLam (PVar Zero))))))

--------------------------------------------------------------------------------
-- One-point bases across the 4-corner substructural lattice (zeta, kappa, rho, iota)
--------------------------------------------------------------------------------

-- | Selector for the four canonical single-combinator one-point bases.
data BasisKind
    = BasisZeta
    | BasisKappa
    | BasisRho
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

-- | Level-0 primitive Rosser @rho@-trees (@T, Q, I, J@; non-recursive for totality).
data RhoPrim
    = RP_T
    | RP_Q
    | RP_I
    | RP_J
    deriving (Eq, Show)

-- | Level-1 Rosser @rho@-tree tag for @R = J T@ (non-recursive for totality).
data RhoR = RR_R
    deriving (Eq, Show)

-- | Level-2 Rosser @rho@-tree tags for @C = R R R@ and @B = R (Q T) (J R)@.
data RhoCB
    = RCB_C
    | RCB_B
    deriving (Eq, Show)

-- | Primitive Rosser @rho@ binary trees: @T@ (3), @Q@ (4), @I@ (6), @J@ (7).
rhoPrimTree :: RhoPrim -> BetaTree
rhoPrimTree RP_T = BApp BLeaf (BApp BLeaf BLeaf)
rhoPrimTree RP_Q = BApp BLeaf (BApp BLeaf (BApp BLeaf BLeaf))
rhoPrimTree RP_I = BApp BLeaf (BApp BLeaf (BApp (BApp BLeaf BLeaf) (BApp BLeaf BLeaf)))
rhoPrimTree RP_J = BApp BLeaf (BApp BLeaf (BApp (BApp BLeaf (BApp BLeaf (BApp BLeaf BLeaf))) BLeaf))

-- | Rosser @R = J T@ (10 @rho@ leaves, @\a b c. b c a@).
rhoRTree :: RhoR -> BetaTree
rhoRTree RR_R = BApp (rhoPrimTree RP_J) (rhoPrimTree RP_T)

-- | Rosser @C = R R R@ (30 @rho@ leaves) and @B = R (Q T) (J R)@ (34 @rho@ leaves).
rhoCBTree :: RhoCB -> BetaTree
rhoCBTree RCB_C = BApp (BApp (rhoRTree RR_R) (rhoRTree RR_R)) (rhoRTree RR_R)
rhoCBTree RCB_B =
    BApp
        (BApp (rhoRTree RR_R) (BApp (rhoPrimTree RP_Q) (rhoPrimTree RP_T)))
        (BApp (rhoPrimTree RP_J) (rhoRTree RR_R))

-- | Selector for derived one-point combinator trees with compiled source tables.
data BasisComb
    = BC_Zeta_B
    | BC_Zeta_C
    | BC_Zeta_I
    | BC_Kappa_I
    | BC_Kappa_K
    | BC_Kappa_C
    | BC_Kappa_B
    | BC_Rho_T
    | BC_Rho_Q
    | BC_Rho_I
    | BC_Rho_J
    | BC_Rho_R
    | BC_Rho_C
    | BC_Rho_B
    | BC_Rho_W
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

-- | Pure lambda definition of each canonical one-point basis leaf (1-arg for SourceTable).
basisLeaf :: BasisKind -> PTerm
basisLeaf BasisZeta =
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
basisLeaf BasisKappa =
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
basisLeaf BasisRho =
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
basisCombTree BC_Zeta_B = BApp BLeaf BLeaf
basisCombTree BC_Zeta_C = BApp BLeaf (BApp BLeaf (BApp BLeaf BLeaf))
basisCombTree BC_Zeta_I = BApp BLeaf (BApp (BApp BLeaf (BApp (BApp BLeaf BLeaf) (BApp BLeaf BLeaf))) BLeaf)
basisCombTree BC_Kappa_I = BApp (BApp BLeaf (BApp BLeaf BLeaf)) BLeaf
basisCombTree BC_Kappa_K = BApp (BApp (BApp BLeaf BLeaf) (BApp BLeaf BLeaf)) BLeaf
basisCombTree BC_Kappa_C = BApp BLeaf (BApp (BApp BLeaf (BApp BLeaf BLeaf)) BLeaf)
basisCombTree BC_Kappa_B = BApp (BApp (BApp BLeaf BLeaf) (BApp (BApp BLeaf BLeaf) BLeaf)) BLeaf
basisCombTree BC_Rho_T = rhoPrimTree RP_T
basisCombTree BC_Rho_Q = rhoPrimTree RP_Q
basisCombTree BC_Rho_I = rhoPrimTree RP_I
basisCombTree BC_Rho_J = rhoPrimTree RP_J
basisCombTree BC_Rho_R = rhoRTree RR_R
basisCombTree BC_Rho_C = rhoCBTree RCB_C
basisCombTree BC_Rho_B = rhoCBTree RCB_B
basisCombTree BC_Rho_W =
    BApp
        (BApp (rhoCBTree RCB_B) (BApp (rhoRTree RR_R) (rhoPrimTree RP_T)))
        ( BApp
            (BApp (rhoCBTree RCB_B) (BApp (rhoRTree RR_R) (rhoPrimTree RP_I)))
            (BApp (rhoCBTree RCB_C) (BApp (BApp (rhoCBTree RCB_B) (rhoPrimTree RP_J)) (rhoPrimTree RP_T)))
        )

-- | Principal simple type scheme of @zeta@ and @kappa@ (1-arg for SourceTable).
basisScheme :: BasisKind -> Form
basisScheme BasisZeta =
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
basisScheme BasisKappa =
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

-- | Linear @BCI@ one-point basis @zeta = \f. f C B I@.
zetaLam :: PTerm
zetaLam = basisLeaf BasisZeta

-- | @B = zeta zeta@ (2 leaves).
zetaB :: BetaTree
zetaB = basisCombTree BC_Zeta_B

-- | @C = zeta (zeta (zeta zeta))@ (4 leaves).
zetaC :: BetaTree
zetaC = basisCombTree BC_Zeta_C

-- | @I = zeta ((zeta ((zeta zeta) (zeta zeta))) zeta)@ (7 leaves).
zetaI :: BetaTree
zetaI = basisCombTree BC_Zeta_I

-- | Principal linear type scheme of @zeta@ with fresh atom variables @0..7@.
zetaScheme :: Form
zetaScheme = basisScheme BasisZeta

-- | Compile a closed @BCI@ Hilbert proof term to a @zeta@ binary tree.
compileBCIToZeta :: HTerm -> BetaTree
compileBCIToZeta HB = basisCombTree BC_Zeta_B
compileBCIToZeta HC = basisCombTree BC_Zeta_C
compileBCIToZeta HI = basisCombTree BC_Zeta_I
compileBCIToZeta (HApp f a) = BApp (compileBCIToZeta f) (compileBCIToZeta a)
compileBCIToZeta _ = BLeaf

-- | Affine @BCK@ one-point basis @kappa = \f. f K* B C@ where @K* = \x y. y@.
kappaLam :: PTerm
kappaLam = basisLeaf BasisKappa

-- | @I = (kappa (kappa kappa)) kappa@ (4 leaves).
kappaI :: BetaTree
kappaI = basisCombTree BC_Kappa_I

-- | @K = ((kappa kappa) (kappa kappa)) kappa@ (5 leaves).
kappaK :: BetaTree
kappaK = basisCombTree BC_Kappa_K

-- | @C = kappa ((kappa (kappa kappa)) kappa)@ (5 leaves).
kappaC :: BetaTree
kappaC = basisCombTree BC_Kappa_C

-- | @B = ((kappa kappa) ((kappa kappa) kappa)) kappa@ (6 leaves).
kappaB :: BetaTree
kappaB = basisCombTree BC_Kappa_B

-- | Principal affine type scheme of @kappa@ with fresh atom variables @0..8@.
kappaScheme :: Form
kappaScheme = basisScheme BasisKappa

-- | Compile a closed @BCK@ Hilbert proof term to a @kappa@ binary tree.
compileBCKToKappa :: HTerm -> BetaTree
compileBCKToKappa HB = basisCombTree BC_Kappa_B
compileBCKToKappa HC = basisCombTree BC_Kappa_C
compileBCKToKappa HK = basisCombTree BC_Kappa_K
compileBCKToKappa HI = basisCombTree BC_Kappa_I
compileBCKToKappa (HApp f a) = BApp (compileBCKToKappa f) (compileBCKToKappa a)
compileBCKToKappa _ = BLeaf

-- | Rosser's (1935) relevant @BCIW@ / @{I, J}@ one-point basis @rho = \f. f J I I@.
rhoLam :: PTerm
rhoLam = basisLeaf BasisRho

-- | @T = rho (rho rho)@ (3 leaves, @\x y. y x@).
rhoT :: BetaTree
rhoT = basisCombTree BC_Rho_T

-- | @Q = rho (rho (rho rho))@ (4 leaves, @\a b c. a (c b)@).
rhoQ :: BetaTree
rhoQ = basisCombTree BC_Rho_Q

-- | @I = rho (rho ((rho rho) (rho rho)))@ (6 leaves).
rhoI :: BetaTree
rhoI = basisCombTree BC_Rho_I

-- | @J = rho (rho ((rho (rho (rho rho))) rho))@ (7 leaves).
rhoJ :: BetaTree
rhoJ = basisCombTree BC_Rho_J

-- | @R = J T@ (10 leaves, @\a b c. b c a@).
rhoR :: BetaTree
rhoR = basisCombTree BC_Rho_R

-- | @C = R R R@ (30 leaves, @\a b c. a c b@).
rhoC :: BetaTree
rhoC = basisCombTree BC_Rho_C

-- | @B = R (Q T) (J R)@ (34 leaves, @\a b c. a (b c)@).
rhoB :: BetaTree
rhoB = basisCombTree BC_Rho_B

-- | @W = B (R T) (B (R I) (C (B J T)))@ (152 leaves, @\f x. f x x@).
rhoW :: BetaTree
rhoW = basisCombTree BC_Rho_W

-- | Compile a closed relevant @BCIW@ Hilbert proof term to a Rosser @rho@ binary tree.
compileBCIWToRho :: HTerm -> BetaTree
compileBCIWToRho HB = basisCombTree BC_Rho_B
compileBCIWToRho HC = basisCombTree BC_Rho_C
compileBCIWToRho HW = basisCombTree BC_Rho_W
compileBCIWToRho HI = basisCombTree BC_Rho_I
compileBCIWToRho (HApp f a) = BApp (compileBCIWToRho f) (compileBCIWToRho a)
compileBCIWToRho _ = BLeaf

-- | Barker's (2001) Iota lambda term @iota = \f. f S K@ (@BCIWK@ / @{S, K}@, default).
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
