{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Track 2 closed Dependent Core programs for verified Busy Beaver / Gödel
consistency thresholds (@BB_BLC@, @BB_iota@, @.comb@) and Hilbert checker
self-bootstrapping:

  1. 'folSig' and 'folSearchExpr': a closed, kernel-typechecked
     ('DHCore.Dep.Force.accepts') Dependent Core program implementing the
     Cantor-coded dovetailing Hilbert First-Order Logic contradiction
     enumerator ("DHCore.Dep.Hilbert.Enumerator") for:
       * 'ThInconsistent' (@{0 = 0, (0 = 0) -> Bot}@ — halts live at Cantor
         index @5@ under @evalRTerm@, @evalComb@, @evalBLC@, and @evalIota@!)
       * 'ThPA' (Peano Arithmetic: 6 base axioms + infinite Induction Scheme)
       * 'ThZF' (Zermelo-Fraenkel Set Theory: 7 base axioms + infinite
         Separation & Replacement Schemes)
  2. 'certSig' and 'hilbertSelfBootstrapExpr': a closed, kernel-typechecked
     Dependent Core implementation of the flat-step Hilbert / MM0 certificate
     verifier ('DHCore.Dep.Hilbert.CertSyntax.checkHilbertCert') applied to
     its own encoded Hilbert proof certificate, lowered through the verified
     pipeline to MicroHs @.comb@, Tromp @BLC@ / @BLC-opt@, and single-@ι@
     Barker Iota.

This module has zero dependency on @-package ghc@.

See Note [Closed Dependent Core Track 2 compilation and Busy Beaver bounds].
-}
module DHCoreHost.Track2 (
    -- * Closed Dependent Core Hilbert FOL contradiction enumerator (PA / ZF / Inconsistent)
    folSig,
    folSearchExpr,
    Track2Metrics (..),
    measureTrack2Expr,

    -- * Closed Dependent Core self-bootstrapping Hilbert checker
    certSig,
    hilbertSelfBootstrapExpr,
    hilbertSelfBootstrapBadExpr,
) where

import DHCore.Dep.Comb (compileIota, compileIotaHalt, compileMhs, decidePureRTerm)
import DHCore.Dep.Comb.BLCSyntax (compileBLC, compileBLCOpt)
import DHCore.Dep.Comb.Syntax (CombTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm)
import qualified DHCore.Dep.Force as DepForce
import DHCore.Dep.Hilbert.EnumeratorSyntax (
    FOLForm (..),
    FOLTerm (..),
    TheoryTag (..),
    paAxiomList,
    zfAxiomList,
 )
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Expr (..), SlotTag (..), Ty (..), unmatchableTy)
import DHCoreHost.BLC (bitsToString, blcStats, bsBits, rtermToBLC, rtermToBLCOpt)
import DHCoreHost.Iota (IotaStats (..), fromKernelIotaTerm, iotaStats)
import Data.List (elemIndex)
import Data.Nat.Dependent (Nat (..))

{- Note [Closed Dependent Core Track 2 compilation and Busy Beaver bounds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
To obtain literal, machine-checked Busy Beaver upper bounds (@BB_BLC(PA)@,
@BB_BLC(ZF)@, @BB_iota(PA)@, @BB_iota(ZF)@) without an untrusted compiler
front end, we construct the FOL contradiction enumerator directly as a closed
'DHCore.Dep.Syntax.Expr' and certify it with 'DHCore.Dep.Force.accepts' and
'decidePureRTerm' before feeding it into the verified kernel compilers
('compileMhs', 'compileBLC', 'compileBLCOpt', 'compileIota',
'compileIotaHalt').

Every de Bruijn variable is constructed through a small lexical scope helper
('Scope', 'v', 'lam', 'fixE', 'letE', 'alt') so every binding index is
resolved by name and double-checked independently by 'DHCore.Dep.Force.accepts'.
-}

-- ---------------------------------------------------------------------------
-- Tiny lexical scope builder for closed DHCore.Dep.Syntax.Expr
-- ---------------------------------------------------------------------------

type Scope = [String]

nat :: Int -> Nat
nat = go Zero
  where
    go acc n
        | n <= 0 = acc
        | otherwise = go (Succ acc) (n - 1)

arr :: Ty -> Ty -> Ty
arr = TArr unmatchableTy

v :: Scope -> String -> Expr
v env name = case elemIndex name env of
    Just idx -> EVar (nat idx)
    Nothing -> error ("DHCoreHost.Track2: unbound lexical variable " ++ name ++ " in " ++ show env)

lam :: Scope -> String -> Ty -> (Scope -> Expr) -> Expr
lam env x ty body = ELam ty (body (x : env))

lam2 :: Scope -> (String, Ty) -> (String, Ty) -> (Scope -> Expr) -> Expr
lam2 env (x, tx) (y, ty) body = lam env x tx (\e1 -> lam e1 y ty body)

lam3 :: Scope -> (String, Ty) -> (String, Ty) -> (String, Ty) -> (Scope -> Expr) -> Expr
lam3 env (x, tx) (y, ty) (z, tz) body = lam env x tx (\e1 -> lam2 e1 (y, ty) (z, tz) body)

fixE :: Scope -> String -> Ty -> (Scope -> Expr) -> Expr
fixE env f ty body = EFix ty (body (f : env))

letE :: Scope -> String -> Ty -> Expr -> (Scope -> Expr) -> Expr
letE env x ty rhs body = ELet ty rhs (body (x : env))

app1 :: Expr -> Expr -> Expr
app1 = EApp

app2 :: Expr -> Expr -> Expr -> Expr
app2 f a b = EApp (EApp f a) b

app3 :: Expr -> Expr -> Expr -> Expr -> Expr
app3 f a b c = EApp (EApp (EApp f a) b) c

con0 :: Int -> Int -> Expr
con0 d c = ECon (nat d) (nat c) [] [] [] [] []

con1 :: Int -> Int -> Expr -> Expr
con1 d c a = ECon (nat d) (nat c) [] [TagTm] [] [] [a]

con2 :: Int -> Int -> Expr -> Expr -> Expr
con2 d c a b = ECon (nat d) (nat c) [] [TagTm, TagTm] [] [] [a, b]

con3 :: Int -> Int -> Expr -> Expr -> Expr -> Expr
con3 d c a b x = ECon (nat d) (nat c) [] [TagTm, TagTm, TagTm] [] [] [a, b, x]

-- | Exact bit-size and node-count metrics for a closed Track 2 Expr.
data Track2Metrics = Track2Metrics
    { t2Label :: !String
    , t2Accepted :: !Bool
    , t2Pure :: !Bool
    , t2BLCBits :: !Int
    , t2BLCOptBits :: !Int
    , t2IotaLeaves :: !Integer
    , t2IotaBits :: !Integer
    , t2IotaHaltLeaves :: !Integer
    , t2IotaHaltBits :: !Integer
    , t2CombNodes :: !Int
    }
    deriving (Eq, Show)

combNodeCount :: CombTerm -> Int
combNodeCount (CApp f a) = 1 + combNodeCount f + combNodeCount a
combNodeCount _ = 1

-- | Certify a closed Expr in the kernel and measure BLC, BLC-opt, Barker Iota, and MicroHs .comb sizes.
measureTrack2Expr :: String -> Sig -> Expr -> Track2Metrics
measureTrack2Expr label sig e =
    let okAcc = DepForce.accepts sig e
        okPure = maybe False (const True) (decidePureRTerm (eraseTerm e))
        blcRaw = case rtermToBLC sig (eraseTerm e) of
            Right t -> bsBits (blcStats t)
            Left _ -> length (bitsToString (compileBLC sig e))
        blcOpt = case rtermToBLCOpt sig (eraseTerm e) of
            Right t -> bsBits (blcStats t)
            Left _ -> length (bitsToString (compileBLCOpt sig e))
        mhsNodes = combNodeCount (compileMhs sig e)
        iRawLeaves = case fromKernelIotaTerm (compileIota sig e) of
            Right t -> isIotaLeaves (iotaStats t)
            Left _ -> 0
        iHaltLeaves = case fromKernelIotaTerm (compileIotaHalt sig e) of
            Right t -> isIotaLeaves (iotaStats t)
            Left _ -> 0
     in Track2Metrics
            { t2Label = label
            , t2Accepted = okAcc
            , t2Pure = okPure
            , t2BLCBits = blcRaw
            , t2BLCOptBits = blcOpt
            , t2IotaLeaves = iRawLeaves
            , t2IotaBits = if iRawLeaves > 0 then 2 * iRawLeaves - 1 else 0
            , t2IotaHaltLeaves = iHaltLeaves
            , t2IotaHaltBits = if iHaltLeaves > 0 then 2 * iHaltLeaves - 1 else 0
            , t2CombNodes = mhsNodes
            }

-- ---------------------------------------------------------------------------
-- Part 1: Closed Dependent Core Hilbert FOL Contradiction Enumerator (PA/ZF)
-- ---------------------------------------------------------------------------
--
-- Signature declarations (0-based):
--   0: Bool      = False | True
--   1: Nat       = Z | S Nat
--   2: PairNat   = MkPair Nat Nat
--   3: FOLTerm   = FTVar Nat | FTZero | FTSucc FOLTerm | FTAdd FOLTerm FOLTerm | FTMul FOLTerm FOLTerm
--   4: FOLForm   = FBot | FEq FOLTerm FOLTerm | FMem FOLTerm FOLTerm | FImp FOLForm FOLForm | FAll FOLForm
--   5: FOLProof  = PAxTheory Nat | PAxSchema Nat FOLForm | PAxK FOLForm FOLForm
--                | PAxS FOLForm FOLForm FOLForm | PAxDNE FOLForm | PAxUI FOLForm FOLTerm
--                | PAxAllImp FOLForm FOLForm | PAxAllVac FOLForm
--                | PAxEqRefl | PAxEqSym | PAxEqTrans | PAxEqCong FOLForm FOLTerm FOLTerm
--                | PMP FOLProof FOLProof | PGen FOLProof
--   6: MaybeForm = NothingF | JustF FOLForm
--   7: ListForm  = NilF | ConsF FOLForm ListForm
--   8: MaybeNat  = NothingN | JustN Nat

folSig :: Sig
folSig =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField tNat]]
    , MkDecl [] [MkCon [SField tNat, SField tNat]]
    , MkDecl
        []
        [ MkCon [SField tNat]
        , MkCon []
        , MkCon [SField tTerm]
        , MkCon [SField tTerm, SField tTerm]
        , MkCon [SField tTerm, SField tTerm]
        ]
    , MkDecl
        []
        [ MkCon []
        , MkCon [SField tTerm, SField tTerm]
        , MkCon [SField tTerm, SField tTerm]
        , MkCon [SField tForm, SField tForm]
        , MkCon [SField tForm]
        ]
    , MkDecl
        []
        [ MkCon [SField tNat]
        , MkCon [SField tNat, SField tForm]
        , MkCon [SField tForm, SField tForm]
        , MkCon [SField tForm, SField tForm, SField tForm]
        , MkCon [SField tForm]
        , MkCon [SField tForm, SField tTerm]
        , MkCon [SField tForm, SField tForm]
        , MkCon [SField tForm]
        , MkCon []
        , MkCon []
        , MkCon []
        , MkCon [SField tForm, SField tTerm, SField tTerm]
        , MkCon [SField tProof, SField tProof]
        , MkCon [SField tProof]
        ]
    , MkDecl [] [MkCon [], MkCon [SField tForm]]
    , MkDecl [] [MkCon [], MkCon [SField tForm, SField tListForm]]
    , MkDecl [] [MkCon [], MkCon [SField tNat]]
    ]
  where
    tNat = TCon (nat 1)
    tTerm = TCon (nat 3)
    tForm = TCon (nat 4)
    tProof = TCon (nat 5)
    tListForm = TCon (nat 7)

fTBool, fTNat, fTPair, fTTerm, fTForm, fTProof, fTMaybeF, fTListF, fTMaybeN :: Ty
fTBool = TCon (nat 0)
fTNat = TCon (nat 1)
fTPair = TCon (nat 2)
fTTerm = TCon (nat 3)
fTForm = TCon (nat 4)
fTProof = TCon (nat 5)
fTMaybeF = TCon (nat 6)
fTListF = TCon (nat 7)
fTMaybeN = TCon (nat 8)

eFalseF, eTrueF, eZF :: Expr
eFalseF = con0 0 0
eTrueF = con0 0 1
eZF = con0 1 0

eSF :: Expr -> Expr
eSF = con1 1 1

eNatF :: Int -> Expr
eNatF n
    | n <= 0 = eZF
    | otherwise = eSF (eNatF (n - 1))

ePairF :: Expr -> Expr -> Expr
ePairF = con2 2 0

eFTVarF :: Expr -> Expr
eFTVarF = con1 3 0

eFTZeroF :: Expr
eFTZeroF = con0 3 1

eFTSuccF :: Expr -> Expr
eFTSuccF = con1 3 2

eFTAddF, eFTMulF :: Expr -> Expr -> Expr
eFTAddF = con2 3 3
eFTMulF = con2 3 4

eFBotF :: Expr
eFBotF = con0 4 0

eFEqF, eFMemF, eFImpF :: Expr -> Expr -> Expr
eFEqF = con2 4 1
eFMemF = con2 4 2
eFImpF = con2 4 3

eFAllF :: Expr -> Expr
eFAllF = con1 4 4

eNotF :: Expr -> Expr
eNotF a = eFImpF a eFBotF

eAndF, eOrF, eIffF :: Expr -> Expr -> Expr
eAndF a b = eNotF (eFImpF a (eNotF b))
eOrF a b = eFImpF (eNotF a) b
eIffF a b = eAndF (eFImpF a b) (eFImpF b a)

eExF :: Expr -> Expr
eExF a = eNotF (eFAllF (eNotF a))

eNothingF :: Expr
eNothingF = con0 6 0

eJustF :: Expr -> Expr
eJustF = con1 6 1

eNilF :: Expr
eNilF = con0 7 0

eConsF :: Expr -> Expr -> Expr
eConsF = con2 7 1

eNothingN :: Expr
eNothingN = con0 8 0

eJustN :: Expr -> Expr
eJustN = con1 8 1

encodeNatVal :: Nat -> Expr
encodeNatVal Zero = eZF
encodeNatVal (Succ n) = eSF (encodeNatVal n)

encodeTermVal :: FOLTerm -> Expr
encodeTermVal (FTVar x) = eFTVarF (encodeNatVal x)
encodeTermVal FTZero = eFTZeroF
encodeTermVal (FTSucc t) = eFTSuccF (encodeTermVal t)
encodeTermVal (FTAdd a b) = eFTAddF (encodeTermVal a) (encodeTermVal b)
encodeTermVal (FTMul a b) = eFTMulF (encodeTermVal a) (encodeTermVal b)

encodeFormVal :: FOLForm -> Expr
encodeFormVal FBot = eFBotF
encodeFormVal (FEq a b) = eFEqF (encodeTermVal a) (encodeTermVal b)
encodeFormVal (FMem a b) = eFMemF (encodeTermVal a) (encodeTermVal b)
encodeFormVal (FImp a b) = eFImpF (encodeFormVal a) (encodeFormVal b)
encodeFormVal (FAll a) = eFAllF (encodeFormVal a)

encodeFormList :: [FOLForm] -> Expr
encodeFormList [] = eNilF
encodeFormList (f : fs) = eConsF (encodeFormVal f) (encodeFormList fs)

{- | Closed, kernel-verified Dependent Core program implementing the Cantor-coded
dovetailing Hilbert FOL contradiction enumerator for 'ThInconsistent', 'ThPA',
and 'ThZF'.

Because 'DHCore.Dep.Hilbert.Enumerator' proves @DerivesFOL th FBot <=> exists n. haltsAt th n == True@,
this closed 'Expr' (certified by 'DHCore.Dep.Force.accepts folSig') halts if
and only if theory @th@ is inconsistent. On 'ThInconsistent', it halts at
Cantor index @5@ and reduces to Scott @True@ (and single leaf @ι@ under
'compileIotaHalt').
-}
folSearchExpr :: TheoryTag -> Expr
folSearchExpr th =
    letE [] "andB" (arr fTBool (arr fTBool fTBool)) defAndB $ \e1 ->
        letE e1 "eqNat" (arr fTNat (arr fTNat fTBool)) (defEqNat e1) $ \e2 ->
            letE e2 "shiftVar" (arr fTNat (arr fTNat fTNat)) (defShiftVar e2) $ \e3 ->
                letE e3 "thick" (arr fTNat (arr fTNat fTMaybeN)) (defThick e3) $ \e4 ->
                    letE e4 "eqTerm" (arr fTTerm (arr fTTerm fTBool)) (defEqTerm e4) $ \e5 ->
                        letE e5 "eqForm" (arr fTForm (arr fTForm fTBool)) (defEqForm e5) $ \e6 ->
                            letE e6 "shiftTerm" (arr fTNat (arr fTTerm fTTerm)) (defShiftTerm e6) $ \e7 ->
                                letE e7 "shiftForm" (arr fTNat (arr fTForm fTForm)) (defShiftForm e7) $ \e8 ->
                                    letE e8 "substTerm" (arr fTNat (arr fTTerm (arr fTTerm fTTerm))) (defSubstTerm e8) $ \e9 ->
                                        letE e9 "substForm" (arr fTNat (arr fTTerm (arr fTForm fTForm))) (defSubstForm e9) $ \e10 ->
                                            letE e10 "unpair" (arr fTNat fTPair) (defUnpair e10) $ \e11 ->
                                                letE e11 "decTerm" (arr fTNat (arr fTNat fTTerm)) (defDecTerm e11) $ \e12 ->
                                                    letE e12 "decForm" (arr fTNat (arr fTNat fTForm)) (defDecForm e12) $ \e13 ->
                                                        letE e13 "decProof" (arr fTNat (arr fTNat fTProof)) (defDecProof e13) $ \e14 ->
                                                            letE e14 "lookupF" (arr fTNat (arr fTListF fTMaybeF)) (defLookupF e14) $ \e15 ->
                                                                letE e15 "axioms" fTListF (defAxioms th) $ \e16 ->
                                                                    letE e16 "checkProof" (arr fTProof fTMaybeF) (defCheckProof th e16) $ \e17 ->
                                                                        letE e17 "search" (arr fTNat fTBool) (defSearch e17) $ \e18 ->
                                                                            app1 (v e18 "search") eZF
  where
    defAndB =
        lam2 [] ("a", fTBool) ("b", fTBool) $ \env ->
            ECase (v env "a") fTBool [eFalseF, v env "b"]

    defEqNat env0 =
        fixE env0 "eqNat" (arr fTNat (arr fTNat fTBool)) $ \env ->
            lam2 env ("x", fTNat) ("y", fTNat) $ \e ->
                ECase
                    (v e "x")
                    fTBool
                    [ ECase (v e "y") fTBool [eTrueF, lam e "_" fTNat (const eFalseF)]
                    , lam e "x'" fTNat $ \e' ->
                        ECase (v e' "y") fTBool [eFalseF, lam e' "y'" fTNat (\e'' -> app2 (v e'' "eqNat") (v e'' "x'") (v e'' "y'"))]
                    ]

    defShiftVar env0 =
        fixE env0 "sv" (arr fTNat (arr fTNat fTNat)) $ \env ->
            lam2 env ("c", fTNat) ("x", fTNat) $ \e ->
                ECase
                    (v e "c")
                    fTNat
                    [ eSF (v e "x")
                    , lam e "c'" fTNat $ \e' ->
                        ECase (v e' "x") fTNat [eZF, lam e' "x'" fTNat (\e'' -> eSF (app2 (v e'' "sv") (v e'' "c'") (v e'' "x'")))]
                    ]

    defThick env0 =
        fixE env0 "tk" (arr fTNat (arr fTNat fTMaybeN)) $ \env ->
            lam2 env ("c", fTNat) ("x", fTNat) $ \e ->
                ECase
                    (v e "c")
                    fTMaybeN
                    [ ECase (v e "x") fTMaybeN [eNothingN, lam e "x'" fTNat (\e' -> eJustN (v e' "x'"))]
                    , lam e "c'" fTNat $ \e' ->
                        ECase
                            (v e' "x")
                            fTMaybeN
                            [ eJustN eZF
                            , lam e' "x'" fTNat $ \e'' ->
                                ECase
                                    (app2 (v e'' "tk") (v e'' "c'") (v e'' "x'"))
                                    fTMaybeN
                                    [eNothingN, lam e'' "y" fTNat (\e3 -> eJustN (eSF (v e3 "y")))]
                            ]
                    ]

    defEqTerm env0 =
        fixE env0 "eqT" (arr fTTerm (arr fTTerm fTBool)) $ \env ->
            lam2 env ("a", fTTerm) ("b", fTTerm) $ \e ->
                ECase
                    (v e "a")
                    fTBool
                    [ lam e "x" fTNat $ \e' ->
                        ECase (v e' "b") fTBool [lam e' "y" fTNat (\e2 -> app2 (v e2 "eqNat") (v e2 "x") (v e2 "y")), eFalseF, lam e' "_" fTTerm (const eFalseF), lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF)]
                    , ECase (v e "b") fTBool [lam e "_" fTNat (const eFalseF), eTrueF, lam e "_" fTTerm (const eFalseF), lam2 e ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e ("_", fTTerm) ("_", fTTerm) (const eFalseF)]
                    , lam e "t1" fTTerm $ \e' ->
                        ECase (v e' "b") fTBool [lam e' "_" fTNat (const eFalseF), eFalseF, lam e' "t2" fTTerm (\e2 -> app2 (v e2 "eqT") (v e2 "t1") (v e2 "t2")), lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF)]
                    , lam2 e ("a1", fTTerm) ("b1", fTTerm) $ \e' ->
                        ECase (v e' "b") fTBool [lam e' "_" fTNat (const eFalseF), eFalseF, lam e' "_" fTTerm (const eFalseF), lam2 e' ("a2", fTTerm) ("b2", fTTerm) (\e2 -> app2 (v e2 "andB") (app2 (v e2 "eqT") (v e2 "a1") (v e2 "a2")) (app2 (v e2 "eqT") (v e2 "b1") (v e2 "b2"))), lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF)]
                    , lam2 e ("a1", fTTerm) ("b1", fTTerm) $ \e' ->
                        ECase (v e' "b") fTBool [lam e' "_" fTNat (const eFalseF), eFalseF, lam e' "_" fTTerm (const eFalseF), lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e' ("a2", fTTerm) ("b2", fTTerm) (\e2 -> app2 (v e2 "andB") (app2 (v e2 "eqT") (v e2 "a1") (v e2 "a2")) (app2 (v e2 "eqT") (v e2 "b1") (v e2 "b2")))]
                    ]

    defEqForm env0 =
        fixE env0 "eqF" (arr fTForm (arr fTForm fTBool)) $ \env ->
            lam2 env ("a", fTForm) ("b", fTForm) $ \e ->
                ECase
                    (v e "a")
                    fTBool
                    [ ECase (v e "b") fTBool [eTrueF, lam2 e ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e ("_", fTForm) ("_", fTForm) (const eFalseF), lam e "_" fTForm (const eFalseF)]
                    , lam2 e ("t1", fTTerm) ("u1", fTTerm) $ \e' ->
                        ECase (v e' "b") fTBool [eFalseF, lam2 e' ("t2", fTTerm) ("u2", fTTerm) (\e2 -> app2 (v e2 "andB") (app2 (v e2 "eqTerm") (v e2 "t1") (v e2 "t2")) (app2 (v e2 "eqTerm") (v e2 "u1") (v e2 "u2"))), lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e' ("_", fTForm) ("_", fTForm) (const eFalseF), lam e' "_" fTForm (const eFalseF)]
                    , lam2 e ("t1", fTTerm) ("u1", fTTerm) $ \e' ->
                        ECase (v e' "b") fTBool [eFalseF, lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e' ("t2", fTTerm) ("u2", fTTerm) (\e2 -> app2 (v e2 "andB") (app2 (v e2 "eqTerm") (v e2 "t1") (v e2 "t2")) (app2 (v e2 "eqTerm") (v e2 "u1") (v e2 "u2"))), lam2 e' ("_", fTForm) ("_", fTForm) (const eFalseF), lam e' "_" fTForm (const eFalseF)]
                    , lam2 e ("a1", fTForm) ("b1", fTForm) $ \e' ->
                        ECase (v e' "b") fTBool [eFalseF, lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e' ("a2", fTForm) ("b2", fTForm) (\e2 -> app2 (v e2 "andB") (app2 (v e2 "eqF") (v e2 "a1") (v e2 "a2")) (app2 (v e2 "eqF") (v e2 "b1") (v e2 "b2"))), lam e' "_" fTForm (const eFalseF)]
                    , lam e "a1" fTForm $ \e' ->
                        ECase (v e' "b") fTBool [eFalseF, lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e' ("_", fTTerm) ("_", fTTerm) (const eFalseF), lam2 e' ("_", fTForm) ("_", fTForm) (const eFalseF), lam e' "a2" fTForm (\e2 -> app2 (v e2 "eqF") (v e2 "a1") (v e2 "a2"))]
                    ]

    defShiftTerm env0 =
        fixE env0 "shT" (arr fTNat (arr fTTerm fTTerm)) $ \env ->
            lam2 env ("c", fTNat) ("t", fTTerm) $ \e ->
                ECase
                    (v e "t")
                    fTTerm
                    [ lam e "x" fTNat (\e' -> eFTVarF (app2 (v e' "shiftVar") (v e' "c") (v e' "x")))
                    , eFTZeroF
                    , lam e "a" fTTerm (\e' -> eFTSuccF (app2 (v e' "shT") (v e' "c") (v e' "a")))
                    , lam2 e ("a", fTTerm) ("b", fTTerm) (\e' -> eFTAddF (app2 (v e' "shT") (v e' "c") (v e' "a")) (app2 (v e' "shT") (v e' "c") (v e' "b")))
                    , lam2 e ("a", fTTerm) ("b", fTTerm) (\e' -> eFTMulF (app2 (v e' "shT") (v e' "c") (v e' "a")) (app2 (v e' "shT") (v e' "c") (v e' "b")))
                    ]

    defShiftForm env0 =
        fixE env0 "shF" (arr fTNat (arr fTForm fTForm)) $ \env ->
            lam2 env ("c", fTNat) ("f", fTForm) $ \e ->
                ECase
                    (v e "f")
                    fTForm
                    [ eFBotF
                    , lam2 e ("a", fTTerm) ("b", fTTerm) (\e' -> eFEqF (app2 (v e' "shiftTerm") (v e' "c") (v e' "a")) (app2 (v e' "shiftTerm") (v e' "c") (v e' "b")))
                    , lam2 e ("a", fTTerm) ("b", fTTerm) (\e' -> eFMemF (app2 (v e' "shiftTerm") (v e' "c") (v e' "a")) (app2 (v e' "shiftTerm") (v e' "c") (v e' "b")))
                    , lam2 e ("a", fTForm) ("b", fTForm) (\e' -> eFImpF (app2 (v e' "shF") (v e' "c") (v e' "a")) (app2 (v e' "shF") (v e' "c") (v e' "b")))
                    , lam e "a" fTForm (\e' -> eFAllF (app2 (v e' "shF") (eSF (v e' "c")) (v e' "a")))
                    ]

    defSubstTerm env0 =
        fixE env0 "sbT" (arr fTNat (arr fTTerm (arr fTTerm fTTerm))) $ \env ->
            lam3 env ("c", fTNat) ("u", fTTerm) ("t", fTTerm) $ \e ->
                ECase
                    (v e "t")
                    fTTerm
                    [ lam e "x" fTNat (\e' -> ECase (app2 (v e' "thick") (v e' "c") (v e' "x")) fTTerm [v e' "u", lam e' "y" fTNat (\e2 -> eFTVarF (v e2 "y"))])
                    , eFTZeroF
                    , lam e "a" fTTerm (\e' -> eFTSuccF (app3 (v e' "sbT") (v e' "c") (v e' "u") (v e' "a")))
                    , lam2 e ("a", fTTerm) ("b", fTTerm) (\e' -> eFTAddF (app3 (v e' "sbT") (v e' "c") (v e' "u") (v e' "a")) (app3 (v e' "sbT") (v e' "c") (v e' "u") (v e' "b")))
                    , lam2 e ("a", fTTerm) ("b", fTTerm) (\e' -> eFTMulF (app3 (v e' "sbT") (v e' "c") (v e' "u") (v e' "a")) (app3 (v e' "sbT") (v e' "c") (v e' "u") (v e' "b")))
                    ]

    defSubstForm env0 =
        fixE env0 "sbF" (arr fTNat (arr fTTerm (arr fTForm fTForm))) $ \env ->
            lam3 env ("c", fTNat) ("u", fTTerm) ("f", fTForm) $ \e ->
                ECase
                    (v e "f")
                    fTForm
                    [ eFBotF
                    , lam2 e ("a", fTTerm) ("b", fTTerm) (\e' -> eFEqF (app3 (v e' "substTerm") (v e' "c") (v e' "u") (v e' "a")) (app3 (v e' "substTerm") (v e' "c") (v e' "u") (v e' "b")))
                    , lam2 e ("a", fTTerm) ("b", fTTerm) (\e' -> eFMemF (app3 (v e' "substTerm") (v e' "c") (v e' "u") (v e' "a")) (app3 (v e' "substTerm") (v e' "c") (v e' "u") (v e' "b")))
                    , lam2 e ("a", fTForm) ("b", fTForm) (\e' -> eFImpF (app3 (v e' "sbF") (v e' "c") (v e' "u") (v e' "a")) (app3 (v e' "sbF") (v e' "c") (v e' "u") (v e' "b")))
                    , lam e "a" fTForm (\e' -> eFAllF (app3 (v e' "sbF") (eSF (v e' "c")) (app2 (v e' "shiftTerm") eZF (v e' "u")) (v e' "a")))
                    ]

    -- Diagonal-stepper Cantor unpair matching DHCore.Dep.Hilbert.CantorSyntax.unpair exactly!
    defUnpair env0 =
        fixE env0 "up" (arr fTNat fTPair) $ \env ->
            lam env "k" fTNat $ \e ->
                ECase
                    (v e "k")
                    fTPair
                    [ ePairF eZF eZF
                    , lam e "k'" fTNat $ \e' ->
                        ECase
                            (app1 (v e' "up") (v e' "k'"))
                            fTPair
                            [ lam2 e' ("m", fTNat) ("n", fTNat) $ \e2 ->
                                ECase (v e2 "n") fTPair [ePairF eZF (eSF (v e2 "m")), lam e2 "n'" fTNat (\e3 -> ePairF (eSF (v e3 "m")) (v e3 "n'"))]
                            ]
                    ]

    defDecTerm env0 =
        fixE env0 "dt" (arr fTNat (arr fTNat fTTerm)) $ \env ->
            lam2 env ("fuel", fTNat) ("n", fTNat) $ \e ->
                ECase
                    (v e "fuel")
                    fTTerm
                    [ eFTZeroF
                    , lam e "k" fTNat $ \e1 ->
                        ECase
                            (v e1 "n")
                            fTTerm
                            [ eFTZeroF
                            , lam e1 "n'" fTNat $ \e2 ->
                                ECase
                                    (app1 (v e2 "unpair") (v e2 "n'"))
                                    fTTerm
                                    [ lam2 e2 ("tag", fTNat) ("p", fTNat) $ \e3 ->
                                        ECase
                                            (v e3 "tag")
                                            fTTerm
                                            [ eFTVarF (v e3 "p")
                                            , lam e3 "t1" fTNat $ \e4 ->
                                                ECase
                                                    (v e4 "t1")
                                                    fTTerm
                                                    [ eFTSuccF (app2 (v e4 "dt") (v e4 "k") (v e4 "p"))
                                                    , lam e4 "t2" fTNat $ \e5 ->
                                                        ECase
                                                            (v e5 "t2")
                                                            fTTerm
                                                            [ ECase (app1 (v e5 "unpair") (v e5 "p")) fTTerm [lam2 e5 ("a", fTNat) ("b", fTNat) (\e6 -> eFTAddF (app2 (v e6 "dt") (v e6 "k") (v e6 "a")) (app2 (v e6 "dt") (v e6 "k") (v e6 "b")))]
                                                            , lam e5 "t3" fTNat $ \e6 ->
                                                                ECase
                                                                    (v e6 "t3")
                                                                    fTTerm
                                                                    [ ECase (app1 (v e6 "unpair") (v e6 "p")) fTTerm [lam2 e6 ("a", fTNat) ("b", fTNat) (\e7 -> eFTMulF (app2 (v e7 "dt") (v e7 "k") (v e7 "a")) (app2 (v e7 "dt") (v e7 "k") (v e7 "b")))]
                                                                    , lam e6 "_" fTNat (const eFTZeroF)
                                                                    ]
                                                            ]
                                                    ]
                                            ]
                                    ]
                            ]
                    ]

    defDecForm env0 =
        fixE env0 "df" (arr fTNat (arr fTNat fTForm)) $ \env ->
            lam2 env ("fuel", fTNat) ("n", fTNat) $ \e ->
                ECase
                    (v e "fuel")
                    fTForm
                    [ eFBotF
                    , lam e "k" fTNat $ \e1 ->
                        ECase
                            (v e1 "n")
                            fTForm
                            [ eFBotF
                            , lam e1 "n'" fTNat $ \e2 ->
                                ECase
                                    (app1 (v e2 "unpair") (v e2 "n'"))
                                    fTForm
                                    [ lam2 e2 ("tag", fTNat) ("p", fTNat) $ \e3 ->
                                        ECase
                                            (v e3 "tag")
                                            fTForm
                                            [ ECase (app1 (v e3 "unpair") (v e3 "p")) fTForm [lam2 e3 ("a", fTNat) ("b", fTNat) (\e4 -> eFEqF (app2 (v e4 "decTerm") (eSF (v e4 "a")) (v e4 "a")) (app2 (v e4 "decTerm") (eSF (v e4 "b")) (v e4 "b")))]
                                            , lam e3 "t1" fTNat $ \e4 ->
                                                ECase
                                                    (v e4 "t1")
                                                    fTForm
                                                    [ ECase (app1 (v e4 "unpair") (v e4 "p")) fTForm [lam2 e4 ("a", fTNat) ("b", fTNat) (\e5 -> eFMemF (app2 (v e5 "decTerm") (eSF (v e5 "a")) (v e5 "a")) (app2 (v e5 "decTerm") (eSF (v e5 "b")) (v e5 "b")))]
                                                    , lam e4 "t2" fTNat $ \e5 ->
                                                        ECase
                                                            (v e5 "t2")
                                                            fTForm
                                                            [ ECase (app1 (v e5 "unpair") (v e5 "p")) fTForm [lam2 e5 ("a", fTNat) ("b", fTNat) (\e6 -> eFImpF (app2 (v e6 "df") (v e6 "k") (v e6 "a")) (app2 (v e6 "df") (v e6 "k") (v e6 "b")))]
                                                            , lam e5 "t3" fTNat $ \e6 ->
                                                                ECase
                                                                    (v e6 "t3")
                                                                    fTForm
                                                                    [ eFAllF (app2 (v e6 "df") (v e6 "k") (v e6 "p"))
                                                                    , lam e6 "_" fTNat (const eFBotF)
                                                                    ]
                                                            ]
                                                    ]
                                            ]
                                    ]
                            ]
                    ]

    -- Proof decoder matching DHCore.Dep.Hilbert.EnumeratorSyntax.decodeFOLProofAt!
    -- Index 0 = PAxTheory 0, Index 1 = PAxTheory 1, Index 5 = PMP (PAxTheory 1) (PAxTheory 0)!
    defDecProof env0 =
        fixE env0 "dp" (arr fTNat (arr fTNat fTProof)) $ \env ->
            lam2 env ("fuel", fTNat) ("n", fTNat) $ \e ->
                let decF eX x = app2 (v eX "decForm") (eSF x) x
                    decT eX x = app2 (v eX "decTerm") (eSF x) x
                    pAxTheory = con1 5 0
                    pAxSchema = con2 5 1
                    pAxK = con2 5 2
                    pAxS = con3 5 3
                    pAxDNE = con1 5 4
                    pAxUI = con2 5 5
                    pAxAllImp = con2 5 6
                    pAxAllVac = con1 5 7
                    pAxEqRefl = con0 5 8
                    pAxEqSym = con0 5 9
                    pAxEqTrans = con0 5 10
                    pAxEqCong = con3 5 11
                    pMP = con2 5 12
                    pGen = con1 5 13
                    -- Dispatch tags 0..13 cleanly
                    dispatchTag e3 tag p =
                        let branch tIdx onZero onSucc =
                                ECase tIdx fTProof [onZero, lam e3 ("tg" ++ show (length e3)) fTNat onSucc]
                         in branch
                                tag
                                (ECase (app1 (v e3 "unpair") p) fTProof [lam2 e3 ("a", fTNat) ("b", fTNat) (\e4 -> pMP (app2 (v e4 "dp") (v e4 "k") (v e4 "a")) (app2 (v e4 "dp") (v e4 "k") (v e4 "b")))])
                                ( \e4 ->
                                    ECase
                                        (v e4 ("tg" ++ show (length e3)))
                                        fTProof
                                        [ pGen (app2 (v e4 "dp") (v e4 "k") (v e4 "p"))
                                        , lam e4 "t2" fTNat $ \e5 ->
                                            ECase
                                                (v e5 "t2")
                                                fTProof
                                                [ pAxTheory (eSF (eSF (v e5 "p")))
                                                , lam e5 "t3" fTNat $ \e6 ->
                                                    ECase
                                                        (v e6 "t3")
                                                        fTProof
                                                        [ pAxSchema eZF (decF e6 (v e6 "p"))
                                                        , lam e6 "t4" fTNat $ \e7 ->
                                                            ECase
                                                                (v e7 "t4")
                                                                fTProof
                                                                [ pAxSchema (eSF eZF) (decF e7 (v e7 "p"))
                                                                , lam e7 "t5" fTNat $ \e8 ->
                                                                    ECase
                                                                        (v e8 "t5")
                                                                        fTProof
                                                                        [ pAxSchema (eSF (eSF eZF)) (decF e8 (v e8 "p"))
                                                                        , lam e8 "t6" fTNat $ \e9 ->
                                                                            ECase
                                                                                (v e9 "t6")
                                                                                fTProof
                                                                                [ ECase (app1 (v e9 "unpair") (v e9 "p")) fTProof [lam2 e9 ("a", fTNat) ("b", fTNat) (\eA -> pAxK (decF eA (v eA "a")) (decF eA (v eA "b")))]
                                                                                , lam e9 "t7" fTNat $ \eA ->
                                                                                    ECase
                                                                                        (v eA "t7")
                                                                                        fTProof
                                                                                        [ ECase (app1 (v eA "unpair") (v eA "p")) fTProof [lam2 eA ("a", fTNat) ("bc", fTNat) (\eB -> ECase (app1 (v eB "unpair") (v eB "bc")) fTProof [lam2 eB ("b", fTNat) ("c", fTNat) (\eC -> pAxS (decF eC (v eC "a")) (decF eC (v eC "b")) (decF eC (v eC "c")))])]
                                                                                        , lam eA "t8" fTNat $ \eB ->
                                                                                            ECase
                                                                                                (v eB "t8")
                                                                                                fTProof
                                                                                                [ pAxDNE (decF eB (v eB "p"))
                                                                                                , lam eB "t9" fTNat $ \eC ->
                                                                                                    ECase
                                                                                                        (v eC "t9")
                                                                                                        fTProof
                                                                                                        [ ECase (app1 (v eC "unpair") (v eC "p")) fTProof [lam2 eC ("phi", fTNat) ("tm", fTNat) (\eD -> pAxUI (decF eD (v eD "phi")) (decT eD (v eD "tm")))]
                                                                                                        , lam eC "t10" fTNat $ \eD ->
                                                                                                            ECase
                                                                                                                (v eD "t10")
                                                                                                                fTProof
                                                                                                                [ ECase (app1 (v eD "unpair") (v eD "p")) fTProof [lam2 eD ("a", fTNat) ("b", fTNat) (\eE -> pAxAllImp (decF eE (v eE "a")) (decF eE (v eE "b")))]
                                                                                                                , lam eD "t11" fTNat $ \eE ->
                                                                                                                    ECase
                                                                                                                        (v eE "t11")
                                                                                                                        fTProof
                                                                                                                        [ pAxAllVac (decF eE (v eE "p"))
                                                                                                                        , lam eE "t12" fTNat $ \eF ->
                                                                                                                            ECase
                                                                                                                                (v eF "t12")
                                                                                                                                fTProof
                                                                                                                                [ pAxEqRefl
                                                                                                                                , lam eF "t13" fTNat $ \eG ->
                                                                                                                                    ECase
                                                                                                                                        (v eG "t13")
                                                                                                                                        fTProof
                                                                                                                                        [ pAxEqSym
                                                                                                                                        , lam eG "t14" fTNat $ \eH ->
                                                                                                                                            ECase
                                                                                                                                                (v eH "t14")
                                                                                                                                                fTProof
                                                                                                                                                [ pAxEqTrans
                                                                                                                                                , lam eH "t15" fTNat $ \eI ->
                                                                                                                                                    ECase
                                                                                                                                                        (v eI "t15")
                                                                                                                                                        fTProof
                                                                                                                                                        [ ECase (app1 (v eI "unpair") (v eI "p")) fTProof [lam2 eI ("phi", fTNat) ("tu", fTNat) (\eJ -> ECase (app1 (v eJ "unpair") (v eJ "tu")) fTProof [lam2 eJ ("t", fTNat) ("u", fTNat) (\eK -> pAxEqCong (decF eK (v eK "phi")) (decT eK (v eK "t")) (decT eK (v eK "u")))])]
                                                                                                                                                        , lam eI "_" fTNat (const pAxEqRefl)
                                                                                                                                                        ]
                                                                                                                                                ]
                                                                                                                                        ]
                                                                                                                                ]
                                                                                                                        ]
                                                                                                                ]
                                                                                                        ]
                                                                                                ]
                                                                                        ]
                                                                                ]
                                                                        ]
                                                                ]
                                                        ]
                                                ]
                                        ]
                                )
                 in ECase
                        (v e "fuel")
                        fTProof
                        [ pAxEqRefl
                        , lam e "k" fTNat $ \e1 ->
                            ECase
                                (v e1 "n")
                                fTProof
                                [ pAxTheory eZF
                                , lam e1 "n1" fTNat $ \e2 ->
                                    ECase
                                        (v e2 "n1")
                                        fTProof
                                        [ pAxTheory (eSF eZF)
                                        , lam e2 "n2" fTNat $ \e3 ->
                                            ECase
                                                (app1 (v e3 "unpair") (v e3 "n2"))
                                                fTProof
                                                [lam2 e3 ("tag", fTNat) ("p", fTNat) (\e4 -> dispatchTag e4 (v e4 "tag") (v e4 "p"))]
                                        ]
                                ]
                        ]

    defLookupF env0 =
        fixE env0 "lk" (arr fTNat (arr fTListF fTMaybeF)) $ \env ->
            lam2 env ("i", fTNat) ("fs", fTListF) $ \e ->
                ECase
                    (v e "fs")
                    fTMaybeF
                    [ eNothingF
                    , lam2 e ("f", fTForm) ("rest", fTListF) $ \e' ->
                        ECase (v e' "i") fTMaybeF [eJustF (v e' "f"), lam e' "i'" fTNat (\e2 -> app2 (v e2 "lk") (v e2 "i'") (v e2 "rest"))]
                    ]

    defAxioms ThInconsistent = encodeFormList [FEq FTZero FTZero, FImp (FEq FTZero FTZero) FBot]
    defAxioms ThPA = encodeFormList (paAxiomList Zero)
    defAxioms ThZF = encodeFormList (zfAxiomList Zero)

    defCheckProof tag env0 =
        fixE env0 "chk" (arr fTProof fTMaybeF) $ \env ->
            lam env "pr" fTProof $ \e ->
                let paInd e' phi =
                        eFImpF
                            (app3 (v e' "substForm") eZF eFTZeroF phi)
                            (eFImpF (eFAllF (eFImpF phi (app3 (v e' "substForm") eZF (eFTSuccF (eFTVarF eZF)) (app2 (v e' "shiftForm") (eSF eZF) phi)))) (eFAllF phi))
                    zfSep e' phi =
                        eFAllF
                            ( eExF
                                ( eFAllF
                                    ( eIffF
                                        (eFMemF (eFTVarF eZF) (eFTVarF (eSF eZF)))
                                        (eAndF (eFMemF (eFTVarF eZF) (eFTVarF (eNatF 2))) (app2 (v e' "shiftForm") (eSF eZF) (app2 (v e' "shiftForm") (eSF eZF) phi)))
                                    )
                                )
                            )
                    zfRep e' phi =
                        let sh2 = app2 (v e' "shiftForm") (eSF eZF) (app2 (v e' "shiftForm") (eSF eZF) phi)
                            sh2B = app2 (v e' "shiftForm") (eNatF 2) (app2 (v e' "shiftForm") (eNatF 2) phi)
                         in eFAllF
                                ( eFImpF
                                    ( eFAllF
                                        ( eFImpF
                                            (eFMemF (eFTVarF eZF) (eFTVarF (eSF eZF)))
                                            ( eFAllF
                                                ( eFAllF
                                                    ( eFImpF
                                                        (app3 (v e' "substForm") eZF (eFTVarF (eSF eZF)) sh2)
                                                        (eFImpF (app3 (v e' "substForm") eZF (eFTVarF eZF) sh2) (eFEqF (eFTVarF (eSF eZF)) (eFTVarF eZF)))
                                                    )
                                                )
                                            )
                                        )
                                    )
                                    ( eExF
                                        ( eFAllF
                                            ( eIffF
                                                (eFMemF (eFTVarF eZF) (eFTVarF (eSF eZF)))
                                                (eExF (eAndF (eFMemF (eFTVarF eZF) (eFTVarF (eNatF 3))) sh2B))
                                            )
                                        )
                                    )
                                )
                    schemaBranch e' =
                        case tag of
                            ThInconsistent -> eNothingF
                            ThPA -> ECase (v e' "sid") fTMaybeF [eJustF (paInd e' (v e' "phi")), lam e' "_" fTNat (const eNothingF)]
                            ThZF ->
                                ECase
                                    (v e' "sid")
                                    fTMaybeF
                                    [ eNothingF
                                    , lam e' "s1" fTNat $ \e2 ->
                                        ECase (v e2 "s1") fTMaybeF [eJustF (zfSep e2 (v e2 "phi")), lam e2 "s2" fTNat (\e3 -> ECase (v e3 "s2") fTMaybeF [eJustF (zfRep e3 (v e3 "phi")), lam e3 "_" fTNat (const eNothingF)])]
                                    ]
                 in ECase
                        (v e "pr")
                        fTMaybeF
                        [ lam e "i" fTNat (\e' -> app2 (v e' "lookupF") (v e' "i") (v e' "axioms"))
                        , lam2 e ("sid", fTNat) ("phi", fTForm) schemaBranch
                        , lam2 e ("a", fTForm) ("b", fTForm) (\e' -> eJustF (eFImpF (v e' "a") (eFImpF (v e' "b") (v e' "a"))))
                        , lam3 e ("a", fTForm) ("b", fTForm) ("c", fTForm) (\e' -> eJustF (eFImpF (eFImpF (v e' "a") (eFImpF (v e' "b") (v e' "c"))) (eFImpF (eFImpF (v e' "a") (v e' "b")) (eFImpF (v e' "a") (v e' "c")))))
                        , lam e "a" fTForm (\e' -> eJustF (eFImpF (eFImpF (eFImpF (v e' "a") eFBotF) eFBotF) (v e' "a")))
                        , lam2 e ("phi", fTForm) ("tm", fTTerm) (\e' -> eJustF (eFImpF (eFAllF (v e' "phi")) (app3 (v e' "substForm") eZF (v e' "tm") (v e' "phi"))))
                        , lam2 e ("a", fTForm) ("b", fTForm) (\e' -> eJustF (eFImpF (eFAllF (eFImpF (v e' "a") (v e' "b"))) (eFImpF (eFAllF (v e' "a")) (eFAllF (v e' "b")))))
                        , lam e "a" fTForm (\e' -> eJustF (eFImpF (v e' "a") (eFAllF (app2 (v e' "shiftForm") eZF (v e' "a")))))
                        , eJustF (eFAllF (eFEqF (eFTVarF eZF) (eFTVarF eZF)))
                        , eJustF (eFAllF (eFAllF (eFImpF (eFEqF (eFTVarF (eSF eZF)) (eFTVarF eZF)) (eFEqF (eFTVarF eZF) (eFTVarF (eSF eZF))))))
                        , eJustF (eFAllF (eFAllF (eFAllF (eFImpF (eFEqF (eFTVarF (eNatF 2)) (eFTVarF (eSF eZF))) (eFImpF (eFEqF (eFTVarF (eSF eZF)) (eFTVarF eZF)) (eFEqF (eFTVarF (eNatF 2)) (eFTVarF eZF)))))))
                        , lam3 e ("phi", fTForm) ("t", fTTerm) ("u", fTTerm) (\e' -> eJustF (eFImpF (eFEqF (v e' "t") (v e' "u")) (eFImpF (app3 (v e' "substForm") eZF (v e' "t") (v e' "phi")) (app3 (v e' "substForm") eZF (v e' "u") (v e' "phi")))))
                        , lam2 e ("p1", fTProof) ("p2", fTProof) $ \e' ->
                            ECase
                                (app1 (v e' "chk") (v e' "p1"))
                                fTMaybeF
                                [ eNothingF
                                , lam e' "f1" fTForm $ \e2 ->
                                    ECase
                                        (v e2 "f1")
                                        fTMaybeF
                                        [ eNothingF
                                        , lam2 e2 ("_", fTTerm) ("_", fTTerm) (const eNothingF)
                                        , lam2 e2 ("_", fTTerm) ("_", fTTerm) (const eNothingF)
                                        , lam2 e2 ("dom", fTForm) ("cod", fTForm) $ \e3 ->
                                            ECase
                                                (app1 (v e3 "chk") (v e3 "p2"))
                                                fTMaybeF
                                                [ eNothingF
                                                , lam e3 "f2" fTForm $ \e4 ->
                                                    ECase (app2 (v e4 "eqForm") (v e4 "dom") (v e4 "f2")) fTMaybeF [eNothingF, eJustF (v e4 "cod")]
                                                ]
                                        , lam e2 "_" fTForm (const eNothingF)
                                        ]
                                ]
                        , lam e "p1" fTProof $ \e' ->
                            ECase (app1 (v e' "chk") (v e' "p1")) fTMaybeF [eNothingF, lam e' "f1" fTForm (\e2 -> eJustF (eFAllF (v e2 "f1")))]
                        ]

    defSearch env0 =
        fixE env0 "go" (arr fTNat fTBool) $ \env ->
            lam env "n" fTNat $ \e ->
                let nextCall = app1 (v e "go") (eSF (v e "n"))
                 in ECase
                        (app1 (v e "checkProof") (app2 (v e "decProof") (eSF (v e "n")) (v e "n")))
                        fTBool
                        [ nextCall
                        , lam e "res" fTForm $ \e2 ->
                            ECase
                                (v e2 "res")
                                fTBool
                                [ eTrueF
                                , lam2 e2 ("_", fTTerm) ("_", fTTerm) (\e3 -> app1 (v e3 "go") (eSF (v e3 "n")))
                                , lam2 e2 ("_", fTTerm) ("_", fTTerm) (\e3 -> app1 (v e3 "go") (eSF (v e3 "n")))
                                , lam2 e2 ("_", fTForm) ("_", fTForm) (\e3 -> app1 (v e3 "go") (eSF (v e3 "n")))
                                , lam e2 "_" fTForm (\e3 -> app1 (v e3 "go") (eSF (v e3 "n")))
                                ]
                        ]

-- ---------------------------------------------------------------------------
-- Part 2: Closed Dependent Core Self-Bootstrapping Hilbert Certificate Checker
-- ---------------------------------------------------------------------------
--
-- Signature declarations (0-based):
--   0: Bool       = False | True
--   1: Nat        = Z | S Nat
--   2: Form       = FAtom Nat | FArr Form Form
--   3: FSubst     = FSNil | FSCons Nat Form FSubst
--   4: Step       = HSB Form Form Form | HSC Form Form Form | HSI Form
--                 | HSK Form Form | HSW Form Form | HSS Form Form Form
--                 | HSSubst Nat FSubst | HSMP Nat Nat
--   5: ListForm   = NilF | ConsF Form ListForm
--   6: ListStep   = NilS | ConsS Step ListStep
--   7: MaybeForm  = NothingF | JustF Form

certSig :: Sig
certSig =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField cNat]]
    , MkDecl [] [MkCon [SField cNat], MkCon [SField cForm, SField cForm]]
    , MkDecl [] [MkCon [], MkCon [SField cNat, SField cForm, SField cSubst]]
    , MkDecl
        []
        [ MkCon [SField cForm, SField cForm, SField cForm]
        , MkCon [SField cForm, SField cForm, SField cForm]
        , MkCon [SField cForm]
        , MkCon [SField cForm, SField cForm]
        , MkCon [SField cForm, SField cForm]
        , MkCon [SField cForm, SField cForm, SField cForm]
        , MkCon [SField cNat, SField cSubst]
        , MkCon [SField cNat, SField cNat]
        ]
    , MkDecl [] [MkCon [], MkCon [SField cForm, SField cListF]]
    , MkDecl [] [MkCon [], MkCon [SField cStep, SField cListS]]
    , MkDecl [] [MkCon [], MkCon [SField cForm]]
    ]
  where
    cNat = TCon (nat 1)
    cForm = TCon (nat 2)
    cSubst = TCon (nat 3)
    cStep = TCon (nat 4)
    cListF = TCon (nat 5)
    cListS = TCon (nat 6)

cTBool, cTNat, cTForm, cTSubst, cTStep, cTListF, cTListS, cTMaybeF :: Ty
cTBool = TCon (nat 0)
cTNat = TCon (nat 1)
cTForm = TCon (nat 2)
cTSubst = TCon (nat 3)
cTStep = TCon (nat 4)
cTListF = TCon (nat 5)
cTListS = TCon (nat 6)
cTMaybeF = TCon (nat 7)

{- | Build the self-bootstrapping Hilbert checker applied to an encoded 'ListStep' certificate
and expected target formula, returning 'True' iff the checker verifies the exact target.
-}
buildHilbertBootstrapExpr :: Expr -> Expr -> Expr
buildHilbertBootstrapExpr certExpr targetFormExpr =
    letE [] "andB" (arr cTBool (arr cTBool cTBool)) defAndB $ \e1 ->
        letE e1 "eqNat" (arr cTNat (arr cTNat cTBool)) (defEqNat e1) $ \e2 ->
            letE e2 "eqForm" (arr cTForm (arr cTForm cTBool)) (defEqForm e2) $ \e3 ->
                letE e3 "lkSubst" (arr cTNat (arr cTSubst cTForm)) (defLkSubst e3) $ \e4 ->
                    letE e4 "apSubst" (arr cTSubst (arr cTForm cTForm)) (defApSubst e4) $ \e5 ->
                        letE e5 "lkTape" (arr cTNat (arr cTListF cTMaybeF)) (defLkTape e5) $ \e6 ->
                            letE e6 "chkStep" (arr cTListF (arr cTStep cTMaybeF)) (defChkStep e6) $ \e7 ->
                                letE e7 "chkCert" (arr cTListF (arr cTListS cTMaybeF)) (defChkCert e7) $ \e8 ->
                                    ECase
                                        (app2 (v e8 "chkCert") (con0 5 0) certExpr)
                                        cTBool
                                        [ con0 0 0
                                        , lam e8 "got" cTForm (\e9 -> app2 (v e9 "eqForm") (v e9 "got") targetFormExpr)
                                        ]
  where
    cF = con0 0 0
    cT = con0 0 1
    cAtom = con1 2 0
    cArr = con2 2 1
    cNilF = con0 5 0
    cConsF = con2 5 1
    cNothing = con0 7 0
    cJust = con1 7 1

    defAndB = lam2 [] ("a", cTBool) ("b", cTBool) (\e -> ECase (v e "a") cTBool [cF, v e "b"])

    defEqNat env0 =
        fixE env0 "eqN" (arr cTNat (arr cTNat cTBool)) $ \env ->
            lam2 env ("x", cTNat) ("y", cTNat) $ \e ->
                ECase
                    (v e "x")
                    cTBool
                    [ ECase (v e "y") cTBool [cT, lam e "_" cTNat (const cF)]
                    , lam e "x'" cTNat (\e' -> ECase (v e' "y") cTBool [cF, lam e' "y'" cTNat (\e2 -> app2 (v e2 "eqN") (v e2 "x'") (v e2 "y'"))])
                    ]

    defEqForm env0 =
        fixE env0 "eqF" (arr cTForm (arr cTForm cTBool)) $ \env ->
            lam2 env ("a", cTForm) ("b", cTForm) $ \e ->
                ECase
                    (v e "a")
                    cTBool
                    [ lam e "x" cTNat (\e' -> ECase (v e' "b") cTBool [lam e' "y" cTNat (\e2 -> app2 (v e2 "eqNat") (v e2 "x") (v e2 "y")), lam2 e' ("_", cTForm) ("_", cTForm) (const cF)])
                    , lam2 e ("a1", cTForm) ("b1", cTForm) (\e' -> ECase (v e' "b") cTBool [lam e' "_" cTNat (const cF), lam2 e' ("a2", cTForm) ("b2", cTForm) (\e2 -> app2 (v e2 "andB") (app2 (v e2 "eqF") (v e2 "a1") (v e2 "a2")) (app2 (v e2 "eqF") (v e2 "b1") (v e2 "b2")))])
                    ]

    defLkSubst env0 =
        fixE env0 "lkS" (arr cTNat (arr cTSubst cTForm)) $ \env ->
            lam2 env ("x", cTNat) ("s", cTSubst) $ \e ->
                ECase
                    (v e "s")
                    cTForm
                    [ cAtom (v e "x")
                    , lam3 e ("k", cTNat) ("f", cTForm) ("rest", cTSubst) (\e' -> ECase (app2 (v e' "eqNat") (v e' "x") (v e' "k")) cTForm [app2 (v e' "lkS") (v e' "x") (v e' "rest"), v e' "f"])
                    ]

    defApSubst env0 =
        fixE env0 "apS" (arr cTSubst (arr cTForm cTForm)) $ \env ->
            lam2 env ("s", cTSubst) ("f", cTForm) $ \e ->
                ECase
                    (v e "f")
                    cTForm
                    [ lam e "x" cTNat (\e' -> app2 (v e' "lkSubst") (v e' "x") (v e' "s"))
                    , lam2 e ("a", cTForm) ("b", cTForm) (\e' -> cArr (app2 (v e' "apS") (v e' "s") (v e' "a")) (app2 (v e' "apS") (v e' "s") (v e' "b")))
                    ]

    defLkTape env0 =
        fixE env0 "lkT" (arr cTNat (arr cTListF cTMaybeF)) $ \env ->
            lam2 env ("i", cTNat) ("fs", cTListF) $ \e ->
                ECase
                    (v e "fs")
                    cTMaybeF
                    [ cNothing
                    , lam2 e ("f", cTForm) ("rest", cTListF) (\e' -> ECase (v e' "i") cTMaybeF [cJust (v e' "f"), lam e' "i'" cTNat (\e2 -> app2 (v e2 "lkT") (v e2 "i'") (v e2 "rest"))])
                    ]

    defChkStep env0 =
        lam2 env0 ("tape", cTListF) ("st", cTStep) $ \e ->
            ECase
                (v e "st")
                cTMaybeF
                [ lam3 e ("a", cTForm) ("b", cTForm) ("c", cTForm) (\e' -> cJust (cArr (cArr (v e' "b") (v e' "c")) (cArr (cArr (v e' "a") (v e' "b")) (cArr (v e' "a") (v e' "c")))))
                , lam3 e ("a", cTForm) ("b", cTForm) ("c", cTForm) (\e' -> cJust (cArr (cArr (v e' "a") (cArr (v e' "b") (v e' "c"))) (cArr (v e' "b") (cArr (v e' "a") (v e' "c")))))
                , lam e "a" cTForm (\e' -> cJust (cArr (v e' "a") (v e' "a")))
                , lam2 e ("a", cTForm) ("b", cTForm) (\e' -> cJust (cArr (v e' "a") (cArr (v e' "b") (v e' "a"))))
                , lam2 e ("a", cTForm) ("b", cTForm) (\e' -> cJust (cArr (cArr (v e' "a") (cArr (v e' "a") (v e' "b"))) (cArr (v e' "a") (v e' "b"))))
                , lam3 e ("a", cTForm) ("b", cTForm) ("c", cTForm) (\e' -> cJust (cArr (cArr (v e' "a") (cArr (v e' "b") (v e' "c"))) (cArr (cArr (v e' "a") (v e' "b")) (cArr (v e' "a") (v e' "c")))))
                , lam2 e ("i", cTNat) ("s", cTSubst) (\e' -> ECase (app2 (v e' "lkTape") (v e' "i") (v e' "tape")) cTMaybeF [cNothing, lam e' "f" cTForm (\e2 -> cJust (app2 (v e2 "apSubst") (v e2 "s") (v e2 "f")))])
                , lam2 e ("i", cTNat) ("j", cTNat) $ \e' ->
                    ECase
                        (app2 (v e' "lkTape") (v e' "i") (v e' "tape"))
                        cTMaybeF
                        [ cNothing
                        , lam e' "f1" cTForm $ \e2 ->
                            ECase
                                (v e2 "f1")
                                cTMaybeF
                                [ lam e2 "_" cTNat (const cNothing)
                                , lam2 e2 ("dom", cTForm) ("cod", cTForm) $ \e3 ->
                                    ECase
                                        (app2 (v e3 "lkTape") (v e3 "j") (v e3 "tape"))
                                        cTMaybeF
                                        [ cNothing
                                        , lam e3 "f2" cTForm (\e4 -> ECase (app2 (v e4 "eqForm") (v e4 "dom") (v e4 "f2")) cTMaybeF [cNothing, cJust (v e4 "cod")])
                                        ]
                                ]
                        ]
                ]

    defChkCert env0 =
        fixE env0 "cc" (arr cTListF (arr cTListS cTMaybeF)) $ \env ->
            lam2 env ("tape", cTListF) ("steps", cTListS) $ \e ->
                ECase
                    (v e "steps")
                    cTMaybeF
                    [ ECase (v e "tape") cTMaybeF [cNothing, lam2 e ("hd", cTForm) ("_", cTListF) (\e' -> cJust (v e' "hd"))]
                    , lam2 e ("st", cTStep) ("rest", cTListS) $ \e' ->
                        ECase
                            (app2 (v e' "chkStep") (v e' "tape") (v e' "st"))
                            cTMaybeF
                            [ cNothing
                            , lam e' "f" cTForm (\e2 -> app2 (v e2 "cc") (cConsF (v e2 "f") (v e2 "tape")) (v e2 "rest"))
                            ]
                    ]

    _ = cNilF

{- | Closed self-bootstrap demo: our verified flat-step Hilbert checker
verifying a 6-step DAG proof of @a0 -> a0@ from @{S, K}@ using uniform
substitution ('HSSubst') and Modus Ponens ('HSMP'):

  0. @S : (a0 -> a1 -> a2) -> (a0 -> a1) -> a0 -> a2@
  1. @Subst 0 [a1 := a0 -> a0, a2 := a0]@ -> @(a0 -> (a0 -> a0) -> a0) -> (a0 -> a0 -> a0) -> a0 -> a0@
  2. @K : a0 -> (a0 -> a0) -> a0@
  3. @MP 1 0@ -> @(a0 -> a0 -> a0) -> a0 -> a0@
  4. @K : a0 -> a0 -> a0@
  5. @MP 1 0@ -> @a0 -> a0@
-}
hilbertSelfBootstrapExpr :: Expr
hilbertSelfBootstrapExpr =
    let n0 = con0 1 0
        n1 = con1 1 1 n0
        n2 = con1 1 1 n1
        a0 = con1 2 0 n0
        a1 = con1 2 0 n1
        a2 = con1 2 0 n2
        arrE = con2 2 1
        s0 = con3 4 5 a0 a1 a2
        sub = con3 3 1 n1 (arrE a0 a0) (con3 3 1 n2 a0 (con0 3 0))
        s1 = con2 4 6 n0 sub
        s2 = con2 4 3 a0 (arrE a0 a0)
        s3 = con2 4 7 n1 n0
        s4 = con2 4 3 a0 a0
        s5 = con2 4 7 n1 n0
        cert = con2 6 1 s0 (con2 6 1 s1 (con2 6 1 s2 (con2 6 1 s3 (con2 6 1 s4 (con2 6 1 s5 (con0 6 0))))))
     in buildHilbertBootstrapExpr cert (arrE a0 a0)

-- | Negative control for the self-bootstrap checker: mismatched Modus Ponens premise reduces to 'False'.
hilbertSelfBootstrapBadExpr :: Expr
hilbertSelfBootstrapBadExpr =
    let n0 = con0 1 0
        n1 = con1 1 1 n0
        a0 = con1 2 0 n0
        a1 = con1 2 0 n1
        arrE = con2 2 1
        s0 = con2 4 3 a0 a1 -- a0 -> a1 -> a0
        s1 = con2 4 7 n0 n0 -- invalid MP: (a0 -> a1 -> a0) applied to itself!
        cert = con2 6 1 s0 (con2 6 1 s1 (con0 6 0))
     in buildHilbertBootstrapExpr cert (arrE a0 a0)
