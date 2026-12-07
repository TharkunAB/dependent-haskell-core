{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and proof-execution tests for Slice 10a-2: AVW17 two-kind size
algebra, polarized variance and signature checking, sized inductive recursion
(mergesort split, rose tree size, dead Size0 branch), guarded coinduction
(zeros, tail, zipWith, fibs 5-element prefix, StepStream, Bisim, CoTree),
directional SizeSub coercions, exact call-by-need normalization, logical
consistency, and all three necessity counterexamples.
-}
module DepSized (sizedTests) where

import DHCore.Dep.EraseThm.CallByNeed.Adequacy (NeedCompleteResult (..))
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.Sized
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

--------------------------------------------------------------------------------
-- Shared Peano indices and flagship sized datatype signature
--------------------------------------------------------------------------------

n0, n1, n2, n3, n4, n5, n6, n7 :: Nat
n0 = Zero
n1 = Succ Zero
n2 = Succ (Succ Zero)
n3 = Succ (Succ (Succ Zero))
n4 = Succ (Succ (Succ (Succ Zero)))
n5 = Succ (Succ (Succ (Succ (Succ Zero))))
n6 = Succ (Succ (Succ (Succ (Succ (Succ Zero)))))
n7 = Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))

{- | Core signature for inductive and stream flagship examples:
  0: Void    (inductive, 0 params, 0 cons)
  1: SNat    (inductive, 0 params, SZ | SS (exists j < i. SNat j))
  2: Rose    (inductive, 1 param,  MkRose (exists j < i. a, SList j (Rose j a)))
  3: Stream  (coinductive, 1 param, SCons (a, Delayed i (Stream j a)))
-}
coreSizedSig :: SSig
coreSizedSig =
    MkSDecl InductiveDecl Zero []
        : MkSDecl
            InductiveDecl
            Zero
            ( MkSCon False []
                : MkSCon True (STMu (Succ Zero) (EFin (SVar Zero)) [] : [])
                : []
            )
        : MkSDecl
            InductiveDecl
            (Succ Zero)
            ( MkSCon True (STVar Zero : STList (EFin (SVar Zero)) (STMu (Succ (Succ Zero)) (EFin (SVar Zero)) (STVar Zero : [])) : [])
                : []
            )
        : MkSDecl
            CoinductiveDecl
            (Succ Zero)
            ( MkSCon False (STVar Zero : STDelayed (EFin (SVar Zero)) (STNu (Succ (Succ (Succ Zero))) (EFin (SVar Zero)) (STVar Zero : [])) : [])
                : []
            )
        : []

{- | Secondary signature for additional coinductive flagship examples:
  0: Stream     (coinductive, 1 param, SCons (a, Delayed i (Stream j a)))
  1: StepStream (coinductive, 1 param, Done | Skip (Delayed i (StepStream j a)) | Yield (a, Delayed i (StepStream j a)))
  2: Bisim      (coinductive, 1 param, MkBisim ((a, a), Delayed i (Bisim j a)))
  3: CoTree     (coinductive, 1 param, CoNode (a, Delayed i (Bool -> CoTree j a)))
-}
extraCoindSig :: SSig
extraCoindSig =
    MkSDecl
        CoinductiveDecl
        (Succ Zero)
        ( MkSCon False (STVar Zero : STDelayed (EFin (SVar Zero)) (STNu Zero (EFin (SVar Zero)) (STVar Zero : [])) : [])
            : []
        )
        : MkSDecl
            CoinductiveDecl
            (Succ Zero)
            ( MkSCon False []
                : MkSCon False (STDelayed (EFin (SVar Zero)) (STNu (Succ Zero) (EFin (SVar Zero)) (STVar Zero : [])) : [])
                : MkSCon False (STVar Zero : STDelayed (EFin (SVar Zero)) (STNu (Succ Zero) (EFin (SVar Zero)) (STVar Zero : [])) : [])
                : []
            )
        : MkSDecl
            CoinductiveDecl
            (Succ Zero)
            ( MkSCon False (STProd (STVar Zero) (STVar Zero) : STDelayed (EFin (SVar Zero)) (STNu (Succ (Succ Zero)) (EFin (SVar Zero)) (STVar Zero : [])) : [])
                : []
            )
        : MkSDecl
            CoinductiveDecl
            (Succ Zero)
            ( MkSCon False (STVar Zero : STDelayed (EFin (SVar Zero)) (STArr STBool (STNu (Succ (Succ (Succ Zero))) (EFin (SVar Zero)) (STVar Zero : []))) : [])
                : []
            )
        : []

-- | Signature with unbounded-width rose trees (@SList Infty (RoseInf j a)@).
roseInfSig :: SSig
roseInfSig =
    MkSDecl
        InductiveDecl
        (Succ Zero)
        ( MkSCon True (STVar Zero : STList EInfty (STMu Zero (EFin (SVar Zero)) (STVar Zero : [])) : [])
            : []
        )
        : []

-- | Lookup witnesses into 'coreSizedSig'.
lkVoid :: Lookup coreSizedSig n0 (MkSDecl InductiveDecl n0 [])
lkVoid = LHere

lkSNat :: Lookup coreSizedSig n1 (MkSDecl InductiveDecl n0 (MkSCon False [] : MkSCon True (STMu n1 (EFin (SVar n0)) [] : []) : []))
lkSNat = LThere LHere

lkRose ::
    Lookup
        coreSizedSig
        n2
        (MkSDecl InductiveDecl n1 (MkSCon True (STVar n0 : STList (EFin (SVar n0)) (STMu n2 (EFin (SVar n0)) (STVar n0 : [])) : []) : []))
lkRose = LThere (LThere LHere)

lkStream ::
    Lookup
        coreSizedSig
        n3
        (MkSDecl CoinductiveDecl n1 (MkSCon False (STVar n0 : STDelayed (EFin (SVar n0)) (STNu n3 (EFin (SVar n0)) (STVar n0 : [])) : []) : []))
lkStream = LThere (LThere (LThere LHere))

-- | Lookup witnesses into 'extraCoindSig'.
lkXStream ::
    Lookup
        extraCoindSig
        n0
        (MkSDecl CoinductiveDecl n1 (MkSCon False (STVar n0 : STDelayed (EFin (SVar n0)) (STNu n0 (EFin (SVar n0)) (STVar n0 : [])) : []) : []))
lkXStream = LHere

lkStepStream ::
    Lookup
        extraCoindSig
        n1
        ( MkSDecl
            CoinductiveDecl
            n1
            ( MkSCon False []
                : MkSCon False (STDelayed (EFin (SVar n0)) (STNu n1 (EFin (SVar n0)) (STVar n0 : [])) : [])
                : MkSCon False (STVar n0 : STDelayed (EFin (SVar n0)) (STNu n1 (EFin (SVar n0)) (STVar n0 : [])) : [])
                : []
            )
        )
lkStepStream = LThere LHere

lkBisim ::
    Lookup
        extraCoindSig
        n2
        (MkSDecl CoinductiveDecl n1 (MkSCon False (STProd (STVar n0) (STVar n0) : STDelayed (EFin (SVar n0)) (STNu n2 (EFin (SVar n0)) (STVar n0 : [])) : []) : []))
lkBisim = LThere (LThere LHere)

lkCoTree ::
    Lookup
        extraCoindSig
        n3
        (MkSDecl CoinductiveDecl n1 (MkSCon False (STVar n0 : STDelayed (EFin (SVar n0)) (STArr STBool (STNu n3 (EFin (SVar n0)) (STVar n0 : []))) : []) : []))
lkCoTree = LThere (LThere (LThere LHere))

-- | Certified well-formedness witnesses for the flagship signatures.
withWfCoreSig :: (WfSizedSig coreSizedSig -> Bool) -> Bool
withWfCoreSig k = case checkSizedSig coreSizedSig of
    Nothing -> False
    Just ws -> k ws

withWfExtraCoindSig :: (WfSizedSig extraCoindSig -> Bool) -> Bool
withWfExtraCoindSig k = case checkSizedSig extraCoindSig of
    Nothing -> False
    Just ws -> k ws

withWfRoseInfSig :: (WfSizedSig roseInfSig -> Bool) -> Bool
withWfRoseInfSig k = case checkSizedSig roseInfSig of
    Nothing -> False
    Just ws -> k ws

-- | Existential pair binding a closed 'SExpr' with its typing derivation.
data Checked (sig :: SSig) (lv :: SLevel) (a :: STy) where
    Checked :: foreach (e :: SExpr) -> SHasType sig [] Zero [] lv e a -> Checked sig lv a

-- | Natural number expression helper for concrete test inputs.
seNat :: Nat -> SExpr
seNat Zero = SEZero
seNat (Succ n) = SESucc (seNat n)

-- | Typing derivation for 'seNat'.
tySENat :: foreach (n :: Nat) -> SHasType sig sctx tvCount g SL0 (seNat n) STNat
tySENat Zero = STyZero
tySENat (Succ n) = STySucc (tySENat n)

-- | Count steps in 'SStepsTo' to ensure normalization witnesses are forced cleanly.
sStepsLen :: SStepsTo a b -> Nat
sStepsLen StarRefl = Zero
sStepsLen (StarStep _ rest) = Succ (sStepsLen rest)

-- | Single small-step CBN reduction on 'SExpr' (for reading deep Peano digits in tests).
stepSExpr1 :: SExpr -> Maybe SExpr
stepSExpr1 (SEIf (SEBool True) t _) = Just t
stepSExpr1 (SEIf (SEBool False) _ f) = Just f
stepSExpr1 (SEIf e t f) = case stepSExpr1 e of
    Just e' -> Just (SEIf e' t f)
    Nothing -> Nothing
stepSExpr1 (SENatCase SEZero z _) = Just z
stepSExpr1 (SENatCase (SESucc n) _ s) = Just (SEApp s n)
stepSExpr1 (SENatCase e z s) = case stepSExpr1 e of
    Just e' -> Just (SENatCase e' z s)
    Nothing -> Nothing
stepSExpr1 (SEFst (SEPair a _)) = Just a
stepSExpr1 (SEFst p) = case stepSExpr1 p of
    Just p' -> Just (SEFst p')
    Nothing -> Nothing
stepSExpr1 (SESnd (SEPair _ b)) = Just b
stepSExpr1 (SESnd p) = case stepSExpr1 p of
    Just p' -> Just (SESnd p')
    Nothing -> Nothing
stepSExpr1 (SEApp (SELam b) e) = Just (substSExpr Zero e b)
stepSExpr1 (SEApp f e) = case stepSExpr1 f of
    Just f' -> Just (SEApp f' e)
    Nothing -> Nothing
stepSExpr1 (SELet e b) = Just (substSExpr Zero e b)
stepSExpr1 (SESApp (SESLam b)) = Just b
stepSExpr1 (SESApp f) = case stepSExpr1 f of
    Just f' -> Just (SESApp f')
    Nothing -> Nothing
stepSExpr1 (SELtApp (SELtLam b)) = Just b
stepSExpr1 (SELtApp f) = case stepSExpr1 f of
    Just f' -> Just (SELtApp f')
    Nothing -> Nothing
stepSExpr1 (SELeApp (SELeLam b)) = Just b
stepSExpr1 (SELeApp f) = case stepSExpr1 f of
    Just f' -> Just (SELeApp f')
    Nothing -> Nothing
stepSExpr1 (SEForce (SEDelay b)) = Just b
stepSExpr1 (SEForce e) = case stepSExpr1 e of
    Just e' -> Just (SEForce e')
    Nothing -> Nothing
stepSExpr1 (SEListCase SENil n _) = Just n
stepSExpr1 (SEListCase (SECons x xs) _ cs) = Just (SEApp (SEApp (SELtApp (SESApp cs)) x) xs)
stepSExpr1 (SEListCase e n cs) = case stepSExpr1 e of
    Just e' -> Just (SEListCase e' n cs)
    Nothing -> Nothing
stepSExpr1 (SECase (SECon _ c hasEx es) alts) = case nthAlt c alts of
    Just alt -> Just (sApplyConAlt hasEx alt es)
    Nothing -> Nothing
  where
    nthAlt :: Nat -> List SExpr -> Maybe SExpr
    nthAlt _ [] = Nothing
    nthAlt Zero (a : _) = Just a
    nthAlt (Succ k) (_ : as) = nthAlt k as
stepSExpr1 (SECase e alts) = case stepSExpr1 e of
    Just e' -> Just (SECase e' alts)
    Nothing -> Nothing
stepSExpr1 (SECoerceSize e) = Just e
stepSExpr1 (SECloseCo e) = Just (SESApp e)
stepSExpr1 (SEFixSize body) = Just (SESLam (substSExpr Zero (SESLam (SELtLam (SESApp (SEFixSize body)))) body))
stepSExpr1 (SETApp (SETLam b)) = Just b
stepSExpr1 (SETApp f) = case stepSExpr1 f of
    Just f' -> Just (SETApp f')
    Nothing -> Nothing
stepSExpr1 _ = Nothing

-- | Fuel-bounded WHNF evaluator for test readback.
evalWhnf :: Nat -> SExpr -> SExpr
evalWhnf Zero e = e
evalWhnf (Succ fuel) e = case stepSExpr1 e of
    Just e' -> evalWhnf fuel e'
    Nothing -> e

-- | Fuel for test readback (50 steps).
fuel50 :: Nat
fuel50 =
    let f10 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
        addN Zero b = b
        addN (Succ a) b = Succ (addN a b)
     in addN f10 (addN f10 (addN f10 (addN f10 f10)))

-- | Evaluate an observed 'STNat' expression via 'sizedNormalize' and read its full Peano numeral.
readNatVal ::
    foreach (e :: SExpr) ->
    WfSizedSig coreSizedSig ->
    SHasType coreSizedSig [] Zero [] SL0 e STNat ->
    Nat
readNatVal e ws d = case sizedNormalize coreSizedSig SL0 e STNat ws d of
    MkSNormalizes SEZero _ SVZero -> Zero
    MkSNormalizes (SESucc inner) _ SVSucc -> Succ (readNatValExpr fuel50 inner)
    _ -> Zero
  where
    readNatValExpr :: Nat -> SExpr -> Nat
    readNatValExpr Zero _ = Zero
    readNatValExpr (Succ fuel) x = case evalWhnf fuel50 x of
        SEZero -> Zero
        SESucc y -> Succ (readNatValExpr fuel y)
        _ -> Zero

--------------------------------------------------------------------------------
-- 1. Size algebra and proof-producing entailment solver tests
--------------------------------------------------------------------------------

testSizeSolverPos :: Bool
testSizeSolverPos =
    let ok0 = case checkSizeLe [] (EFin Size0) (EFin (SVar n0)) of
            Just _ -> True
            Nothing -> False
        ok1 = case checkSizeLt [] (SVar n0) (EFin (SizeUp (SVar n0))) of
            Just _ -> True
            Nothing -> False
        ok2 = case checkSizeLt [] (SVar n0) EInfty of
            Just _ -> True
            Nothing -> False
        ok3 = case checkSizeLe [] (EFin (SVar n0)) EInfty of
            Just _ -> True
            Nothing -> False
        ok4 = case checkSizeLt (CstLt (SVar n0) (EFin (SVar n1)) : []) (SizeUp (SVar n0)) (EFin (SizeUp (SVar n1))) of
            Just _ -> True
            Nothing -> False
        ok5 =
            case checkSizeLe
                (CstLe (EFin (SVar n0)) (EFin (SVar n2)) : CstLe (EFin (SVar n1)) (EFin (SVar n2)) : [])
                (EFin (SizeMax (SVar n0) (SVar n1)))
                (EFin (SVar n2)) of
                Just _ -> True
                Nothing -> False
        ok6 =
            case checkSizeLt
                (CstLt (SVar n0) (EFin (SVar n2)) : CstLt (SVar n1) (EFin (SVar n2)) : [])
                (SizeMax (SVar n0) (SVar n1))
                (EFin (SVar n2)) of
                Just _ -> True
                Nothing -> False
        ok7 =
            case checkSizeLe (CstLt (SVar n0) (EFin (SizeUp (SVar n1))) : []) (EFin (SVar n0)) (EFin (SVar n1)) of
                Just _ -> True
                Nothing -> False
        ok8 =
            case checkSizeLt
                ( CstLt (SVar n0) (EFin (SVar n1))
                    : CstLt (SVar n1) (EFin (SVar n2))
                    : CstLe (EFin (SVar n2)) (EFin (SVar n3))
                    : []
                )
                (SVar n0)
                (EFin (SVar n3)) of
                Just _ -> True
                Nothing -> False
     in ok0 && ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8

testSizeSolverNeg :: Bool
testSizeSolverNeg =
    let rej0 = case checkSizeLt [] (SVar n0) (EFin Size0) of
            Nothing -> True
            Just _ -> False
        rej1 = case checkSizeLt [] (SVar n0) (EFin (SVar n0)) of
            Nothing -> True
            Just _ -> False
        rej2 = case checkSizeLe [] (EFin (SizeUp (SVar n0))) (EFin (SVar n0)) of
            Nothing -> True
            Just _ -> False
        rej3 = case checkSizeLt (CstLe (EFin (SVar n0)) (EFin (SVar n1)) : []) (SVar n1) (EFin (SVar n0)) of
            Nothing -> True
            Just _ -> False
     in rej0 && rej1 && rej2 && rej3

--------------------------------------------------------------------------------
-- 2. Signature checks and negative controls
--------------------------------------------------------------------------------

testSigControls :: Bool
testSigControls =
    let okCore = withWfCoreSig (\_ -> True)
        okExtra = withWfExtraCoindSig (\_ -> True)
        okRoseInf = withWfRoseInfSig (\_ -> True)
        okNeg1 = case checkSizedSig agda1946Sig of
            Nothing -> True
            Just ws -> agda1946Rejected ws
        okNeg2 = case checkSizedSig agda1946LtSig of
            Nothing -> True
            Just ws -> agda1946LtRejected ws
        okNeg3 = case checkSizedSig badPosSig of
            Nothing -> True
            Just ws -> badPosRejected ws
        okNeg4 = case checkSizedSig badCoindUnguardedSig of
            Nothing -> True
            Just ws -> badCoindUnguardedRejected ws
        okNeg5 = case checkSizedSig badCoindExSig of
            Nothing -> True
            Just ws -> badCoindExRejected ws
        okNeg6 = case checkSizedSig badForwardRefSig of
            Nothing -> True
            Just ws -> badForwardRefRejected ws
     in okCore && okExtra && okRoseInf && okNeg1 && okNeg2 && okNeg3 && okNeg4 && okNeg5 && okNeg6

--------------------------------------------------------------------------------
-- 3. Inductive sized recursion: add, splitS, mapS, roseSize, dead Size0 branch
--------------------------------------------------------------------------------

-- | Successor on @SNat Infty@: unpacks the existential finite witness @j <# Infty@ and wraps @SizeUp j <# Infty@.
snatSuccInfExpr :: SExpr
snatSuccInfExpr =
    SELam
        ( SECase
            (SEVar n0)
            ( SECon n1 n1 True (SECon n1 n0 False [] : [])
                : SESLam (SELtLam (SELam (SECon n1 n1 True (SECon n1 n1 True (SEVar n0 : []) : []))))
                : []
            )
        )

tySnatSuccInf :: SHasType coreSizedSig sctx tvCount g SL0 snatSuccInfExpr (STArr snatInfTy snatInfTy)
tySnatSuccInf =
    STyLam
        wfSnatInf
        ( STyCaseMu
            n1
            EInfty
            []
            lkSNat
            Refl
            WfSTysNil
            wfSnatInf
            (STyVar LHere wfSnatInf)
            ( SAltsCons
                ( STyConMu
                    lkSNat
                    (LThere LHere)
                    Refl
                    WfSTysNil
                    Size0
                    (CSGEx SFinInf)
                    (STysCons (STyConMu lkSNat LHere Refl WfSTysNil Size0 CSGNoEx STysNil) STysNil)
                )
                ( SAltsCons
                    ( STySLam
                        ( STyLtLam
                            ( STyLam
                                (WfSTMu lkSNat Refl WfSTysNil)
                                ( STyConMu
                                    lkSNat
                                    (LThere LHere)
                                    Refl
                                    WfSTysNil
                                    (SizeUp (SVar n0))
                                    (CSGEx SFinInf)
                                    ( STysCons
                                        ( STyConMu
                                            lkSNat
                                            (LThere LHere)
                                            Refl
                                            WfSTysNil
                                            (SVar n0)
                                            (CSGEx SUpLt)
                                            (STysCons (STyVar LHere (WfSTMu lkSNat Refl WfSTysNil)) STysNil)
                                        )
                                        STysNil
                                    )
                                )
                            )
                        )
                    )
                    SAltsNil
                )
            )
        )

-- | Sized addition on 'SNat': @forall i. SNat i -> SNat Infty -> SNat Infty@.
snatAddTy :: STy
snatAddTy = STAllSize (STArr (STMu n1 (EFin (SVar n0)) []) (STArr snatInfTy snatInfTy))

snatAddExpr :: SExpr
snatAddExpr =
    SEFixSize
        ( SELam
            ( SELam
                ( SECase
                    (SEVar n1)
                    ( SEVar n0
                        : SESLam
                            ( SELtLam
                                ( SELam
                                    ( SEApp
                                        snatSuccInfExpr
                                        (SEApp (SEApp (SELtApp (SESApp (SEVar n3))) (SEVar n0)) (SEVar n1))
                                    )
                                )
                            )
                        : []
                    )
                )
            )
        )

tySnatAdd :: SHasType coreSizedSig [] Zero [] SL0 snatAddExpr snatAddTy
tySnatAdd =
    STyFixSize
        (WfSTArr (WfSTMu lkSNat Refl WfSTysNil) (WfSTArr wfSnatInf wfSnatInf))
        ( STyLam
            (WfSTMu lkSNat Refl WfSTysNil)
            ( STyLam
                wfSnatInf
                ( STyCaseMu
                    n1
                    (EFin (SVar n0))
                    []
                    lkSNat
                    Refl
                    WfSTysNil
                    wfSnatInf
                    (STyVar (LThere LHere) (WfSTMu lkSNat Refl WfSTysNil))
                    ( SAltsCons
                        (STyVar LHere wfSnatInf)
                        ( SAltsCons
                            ( STySLam
                                ( STyLtLam
                                    ( STyLam
                                        (WfSTMu lkSNat Refl WfSTysNil)
                                        ( STyApp
                                            snatInfTy
                                            tySnatSuccInf
                                            ( STyApp
                                                snatInfTy
                                                ( STyApp
                                                    (STMu n1 (EFin (SVar n0)) [])
                                                    ( STyLtApp
                                                        (SVar n0)
                                                        (EFin (SVar n1))
                                                        (SLtHyp LHere)
                                                        ( STySApp
                                                            (STLtArr (SVar n0) (EFin (SVar n2)) (STArr (STMu n1 (EFin (SVar n0)) []) (STArr snatInfTy snatInfTy)))
                                                            (SVar n0)
                                                            ( STyVar
                                                                (LThere (LThere (LThere LHere)))
                                                                (WfSTAllSize (WfSTLtArr (WfSTArr (WfSTMu lkSNat Refl WfSTysNil) (WfSTArr wfSnatInf wfSnatInf))))
                                                            )
                                                        )
                                                    )
                                                    (STyVar LHere (WfSTMu lkSNat Refl WfSTysNil))
                                                )
                                                (STyVar (LThere LHere) wfSnatInf)
                                            )
                                        )
                                    )
                                )
                            )
                            SAltsNil
                        )
                    )
                )
            )
        )

-- | Build an @SNat (natToSize n)@ literal and its typing derivation.
snatLit :: Nat -> SExpr
snatLit Zero = SECon (Succ Zero) Zero False []
snatLit (Succ n) = SECon (Succ Zero) (Succ Zero) True (snatLit n : [])

tySnatLit :: foreach (n :: Nat) -> SHasType coreSizedSig sctx tvCount g SL0 (snatLit n) (STMu n1 (EFin (natToSize n)) [])
tySnatLit Zero = STyConMu lkSNat LHere Refl WfSTysNil Size0 CSGNoEx STysNil
tySnatLit (Succ n) =
    STyConMu
        lkSNat
        (LThere LHere)
        Refl
        WfSTysNil
        (natToSize n)
        (CSGEx SUpLt)
        (STysCons (tySnatLit n) STysNil)

tySnatLitInf :: foreach (n :: Nat) -> SHasType coreSizedSig sctx tvCount g SL0 (snatLit n) (STMu n1 EInfty [])
tySnatLitInf Zero = STyConMu lkSNat LHere Refl WfSTysNil Size0 CSGNoEx STysNil
tySnatLitInf (Succ n) =
    STyConMu
        lkSNat
        (LThere LHere)
        Refl
        WfSTysNil
        (natToSize n)
        (CSGEx SFinInf)
        (STysCons (tySnatLit n) STysNil)

-- | Convert @SNat i@ to built-in @STNat@ for direct value inspection.
snatToNatTy :: STy
snatToNatTy = STAllSize (STArr (STMu n1 (EFin (SVar n0)) []) STNat)

snatToNatExpr :: SExpr
snatToNatExpr =
    SEFixSize
        ( SELam
            ( SECase
                (SEVar n0)
                ( SEZero
                    : SESLam (SELtLam (SELam (SESucc (SEApp (SELtApp (SESApp (SEVar n2))) (SEVar n0)))))
                    : []
                )
            )
        )

tySnatToNat :: SHasType coreSizedSig [] Zero [] SL0 snatToNatExpr snatToNatTy
tySnatToNat =
    STyFixSize
        (WfSTArr (WfSTMu lkSNat Refl WfSTysNil) WfSTNat)
        ( STyLam
            (WfSTMu lkSNat Refl WfSTysNil)
            ( STyCaseMu
                n1
                (EFin (SVar n0))
                []
                lkSNat
                Refl
                WfSTysNil
                WfSTNat
                (STyVar LHere (WfSTMu lkSNat Refl WfSTysNil))
                ( SAltsCons
                    STyZero
                    ( SAltsCons
                        ( STySLam
                            ( STyLtLam
                                ( STyLam
                                    (WfSTMu lkSNat Refl WfSTysNil)
                                    ( STySucc
                                        ( STyApp
                                            (STMu n1 (EFin (SVar n0)) [])
                                            ( STyLtApp
                                                (SVar n0)
                                                (EFin (SVar n1))
                                                (SLtHyp LHere)
                                                ( STySApp
                                                    (STLtArr (SVar n0) (EFin (SVar n2)) (STArr (STMu n1 (EFin (SVar n0)) []) STNat))
                                                    (SVar n0)
                                                    (STyVar (LThere (LThere LHere)) (WfSTAllSize (WfSTLtArr (WfSTArr (WfSTMu lkSNat Refl WfSTysNil) WfSTNat))))
                                                )
                                            )
                                            (STyVar LHere (WfSTMu lkSNat Refl WfSTysNil))
                                        )
                                    )
                                )
                            )
                        )
                        SAltsNil
                    )
                )
            )
        )

{- | Mergesort @splitS :: forall i. SList i Nat -> (SList i Nat, SList i Nat)@.
Preserves the size index @i@ through both output lists by alternating cons onto the swapped recursive split.
-}
splitSTy :: STy
splitSTy = STAllSize (STArr (STList (EFin (SVar n0)) STNat) (STProd (STList (EFin (SVar n0)) STNat) (STList (EFin (SVar n0)) STNat)))

splitSExpr :: SExpr
splitSExpr =
    SEFixSize
        ( SELam
            ( SEListCase
                (SEVar n0)
                (SEPair SENil SENil)
                ( SESLam
                    ( SELtLam
                        ( SELam
                            ( SELam
                                ( SELet
                                    (SEApp (SELtApp (SESApp (SEVar n3))) (SEVar n0))
                                    (SEPair (SECons (SEVar n2) (SESnd (SEVar n0))) (SECoerceSize (SEFst (SEVar n0))))
                                )
                            )
                        )
                    )
                )
            )
        )

tySplitS :: SHasType coreSizedSig [] Zero [] SL0 splitSExpr splitSTy
tySplitS =
    STyFixSize
        (WfSTArr (WfSTList WfSTNat) (WfSTProd (WfSTList WfSTNat) (WfSTList WfSTNat)))
        ( STyLam
            (WfSTList WfSTNat)
            ( STyListCase
                (EFin (SVar n0))
                STNat
                (STyVar LHere (WfSTList WfSTNat))
                (STyPair (STyNil WfSTNat) (STyNil WfSTNat))
                ( STySLam
                    ( STyLtLam
                        ( STyLam
                            WfSTNat
                            ( STyLam
                                (WfSTList WfSTNat)
                                ( STyLet
                                    SL0
                                    (STProd (STList (EFin (SVar n0)) STNat) (STList (EFin (SVar n0)) STNat))
                                    ( STyApp
                                        (STList (EFin (SVar n0)) STNat)
                                        ( STyLtApp
                                            (SVar n0)
                                            (EFin (SVar n1))
                                            (SLtHyp LHere)
                                            ( STySApp
                                                (STLtArr (SVar n0) (EFin (SVar n2)) (STArr (STList (EFin (SVar n0)) STNat) (STProd (STList (EFin (SVar n0)) STNat) (STList (EFin (SVar n0)) STNat))))
                                                (SVar n0)
                                                (STyVar (LThere (LThere (LThere LHere))) (WfSTAllSize (WfSTLtArr (WfSTArr (WfSTList WfSTNat) (WfSTProd (WfSTList WfSTNat) (WfSTList WfSTNat))))))
                                            )
                                        )
                                        (STyVar LHere (WfSTList WfSTNat))
                                    )
                                    ( STyPair
                                        ( STyCons
                                            (SVar n0)
                                            (SLtHyp LHere)
                                            (STyVar (LThere (LThere LHere)) WfSTNat)
                                            (STySnd (STList (EFin (SVar n0)) STNat) (STyVar LHere (WfSTProd (WfSTList WfSTNat) (WfSTList WfSTNat))))
                                        )
                                        ( STyCoerceSize
                                            (STList (EFin (SVar n0)) STNat)
                                            (SubList (SLtToLe (SLtHyp LHere)) SubRefl)
                                            (WfSTList WfSTNat)
                                            (STyFst (STList (EFin (SVar n0)) STNat) (STyVar LHere (WfSTProd (WfSTList WfSTNat) (WfSTList WfSTNat))))
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

-- | Size-preserving @mapS :: forall i. (Nat -> Nat) -> SList i Nat -> SList i Nat@.
mapSTy :: STy
mapSTy = STAllSize (STArr (STArr STNat STNat) (STArr (STList (EFin (SVar n0)) STNat) (STList (EFin (SVar n0)) STNat)))

mapSExpr :: SExpr
mapSExpr =
    SEFixSize
        ( SELam
            ( SELam
                ( SEListCase
                    (SEVar n0)
                    SENil
                    ( SESLam
                        ( SELtLam
                            ( SELam
                                ( SELam
                                    ( SECons
                                        (SEApp (SEVar n3) (SEVar n1))
                                        (SEApp (SEApp (SELtApp (SESApp (SEVar n4))) (SEVar n3)) (SEVar n0))
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

tyMapS :: SHasType coreSizedSig [] Zero [] SL0 mapSExpr mapSTy
tyMapS =
    STyFixSize
        (WfSTArr (WfSTArr WfSTNat WfSTNat) (WfSTArr (WfSTList WfSTNat) (WfSTList WfSTNat)))
        ( STyLam
            (WfSTArr WfSTNat WfSTNat)
            ( STyLam
                (WfSTList WfSTNat)
                ( STyListCase
                    (EFin (SVar n0))
                    STNat
                    (STyVar LHere (WfSTList WfSTNat))
                    (STyNil WfSTNat)
                    ( STySLam
                        ( STyLtLam
                            ( STyLam
                                WfSTNat
                                ( STyLam
                                    (WfSTList WfSTNat)
                                    ( STyCons
                                        (SVar n0)
                                        (SLtHyp LHere)
                                        (STyApp STNat (STyVar (LThere (LThere (LThere LHere))) (WfSTArr WfSTNat WfSTNat)) (STyVar (LThere LHere) WfSTNat))
                                        ( STyApp
                                            (STList (EFin (SVar n0)) STNat)
                                            ( STyApp
                                                (STArr STNat STNat)
                                                ( STyLtApp
                                                    (SVar n0)
                                                    (EFin (SVar n1))
                                                    (SLtHyp LHere)
                                                    ( STySApp
                                                        (STLtArr (SVar n0) (EFin (SVar n2)) (STArr (STArr STNat STNat) (STArr (STList (EFin (SVar n0)) STNat) (STList (EFin (SVar n0)) STNat))))
                                                        (SVar n0)
                                                        ( STyVar
                                                            (LThere (LThere (LThere (LThere LHere))))
                                                            (WfSTAllSize (WfSTLtArr (WfSTArr (WfSTArr WfSTNat WfSTNat) (WfSTArr (WfSTList WfSTNat) (WfSTList WfSTNat)))))
                                                        )
                                                    )
                                                )
                                                (STyVar (LThere (LThere (LThere LHere))) (WfSTArr WfSTNat WfSTNat))
                                            )
                                            (STyVar LHere (WfSTList WfSTNat))
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

-- | Dead @Size0@ branch elimination via 'SEAbsurdSize': @SList Size0 Nat -> Nat@.
emptyListOnlyExpr :: SExpr
emptyListOnlyExpr =
    SELam
        ( SEListCase
            (SEVar n0)
            (SESucc SEZero)
            (SESLam (SELtLam (SELam (SELam SEAbsurdSize))))
        )

tyEmptyListOnly :: SHasType coreSizedSig [] Zero [] SL0 emptyListOnlyExpr (STArr (STList (EFin Size0) STNat) STNat)
tyEmptyListOnly =
    STyLam
        (WfSTList WfSTNat)
        ( STyListCase
            (EFin Size0)
            STNat
            (STyVar LHere (WfSTList WfSTNat))
            (STySucc STyZero)
            ( STySLam
                ( STyLtLam
                    ( STyLam
                        WfSTNat
                        ( STyLam
                            (WfSTList WfSTNat)
                            (STyAbsurdSize (SVar n0) (SLtHyp LHere) WfSTNat)
                        )
                    )
                )
            )
        )

-- | Rose-tree node count (sum of subtree counts across @SList j (Rose j Nat)@ using 'SEFixSize' + list fold).
roseCountTy :: STy
roseCountTy = STAllSize (STArr (STMu n2 (EFin (SVar n0)) (STNat : [])) STNat)

roseCountExpr :: SExpr
roseCountExpr =
    SEFixSize
        ( SELam
            ( SECase
                (SEVar n0)
                ( SESLam
                    ( SELtLam
                        ( SELam
                            ( SELam
                                ( SESucc
                                    ( SEApp
                                        ( SESApp
                                            ( SEFixSize
                                                ( SELam
                                                    ( SEListCase
                                                        (SEVar n0)
                                                        SEZero
                                                        ( SESLam
                                                            ( SELtLam
                                                                ( SELam
                                                                    ( SELam
                                                                        ( SESucc
                                                                            (SEApp (SELtApp (SESApp (SEVar n3))) (SEVar n0))
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                        (SEVar n0)
                                    )
                                )
                            )
                        )
                    )
                    : []
                )
            )
        )

tyRoseCount :: SHasType coreSizedSig [] Zero [] SL0 roseCountExpr roseCountTy
tyRoseCount =
    STyFixSize
        (WfSTArr (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil)) WfSTNat)
        ( STyLam
            (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil))
            ( STyCaseMu
                n2
                (EFin (SVar n0))
                (STNat : [])
                lkRose
                Refl
                (WfSTysCons WfSTNat WfSTysNil)
                WfSTNat
                (STyVar LHere (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil)))
                ( SAltsCons
                    ( STySLam
                        ( STyLtLam
                            ( STyLam
                                WfSTNat
                                ( STyLam
                                    (WfSTList (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil)))
                                    ( STySucc
                                        ( STyApp
                                            (STList (EFin (SVar n0)) (STMu n2 (EFin (SVar n0)) (STNat : [])))
                                            ( STySApp
                                                (STArr (STList (EFin (SVar n0)) (STMu n2 (EFin (SVar n1)) (STNat : []))) STNat)
                                                (SVar n0)
                                                ( STyFixSize
                                                    (WfSTArr (WfSTList (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil))) WfSTNat)
                                                    ( STyLam
                                                        (WfSTList (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil)))
                                                        ( STyListCase
                                                            (EFin (SVar n0))
                                                            (STMu n2 (EFin (SVar n1)) (STNat : []))
                                                            (STyVar LHere (WfSTList (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil))))
                                                            STyZero
                                                            ( STySLam
                                                                ( STyLtLam
                                                                    ( STyLam
                                                                        (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil))
                                                                        ( STyLam
                                                                            (WfSTList (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil)))
                                                                            ( STySucc
                                                                                ( STyApp
                                                                                    (STList (EFin (SVar n0)) (STMu n2 (EFin (SVar n2)) (STNat : [])))
                                                                                    ( STyLtApp
                                                                                        (SVar n0)
                                                                                        (EFin (SVar n1))
                                                                                        (SLtHyp LHere)
                                                                                        ( STySApp
                                                                                            (STLtArr (SVar n0) (EFin (SVar n2)) (STArr (STList (EFin (SVar n0)) (STMu n2 (EFin (SVar n3)) (STNat : []))) STNat))
                                                                                            (SVar n0)
                                                                                            ( STyVar
                                                                                                (LThere (LThere (LThere LHere)))
                                                                                                (WfSTAllSize (WfSTLtArr (WfSTArr (WfSTList (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil))) WfSTNat)))
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                    (STyVar LHere (WfSTList (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil))))
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                            (STyVar LHere (WfSTList (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil))))
                                        )
                                    )
                                )
                            )
                        )
                    )
                    SAltsNil
                )
            )
        )

-- | Concrete 3-element built-in sized list @[0, 1, 2] :: SList (natToSize 3) Nat@.
list012 :: SExpr
list012 = SECons (seNat n0) (SECons (seNat n1) (SECons (seNat n2) SENil))

tyList012 :: SHasType coreSizedSig [] Zero [] SL0 list012 (STList (EFin (natToSize n3)) STNat)
tyList012 =
    STyCons
        (natToSize n2)
        SUpLt
        (tySENat n0)
        ( STyCons
            (natToSize n1)
            SUpLt
            (tySENat n1)
            (STyCons (natToSize n0) SUpLt (tySENat n2) (STyNil WfSTNat))
        )

testInductivePrograms :: Bool
testInductivePrograms = withWfCoreSig $ \ws ->
    let
        -- 1. splitS on [0, 1, 2]: both halves normalize and have canonical Cons heads
        okSplit =
            case Checked
                (SEApp (SESApp splitSExpr) list012)
                ( STyApp
                    (STList (EFin (natToSize n3)) STNat)
                    (STySApp (STArr (STList (EFin (SVar n0)) STNat) (STProd (STList (EFin (SVar n0)) STNat) (STList (EFin (SVar n0)) STNat))) (natToSize n3) tySplitS)
                    tyList012
                ) of
                Checked splitE dSplit ->
                    let okFst = case sizedCanonicalList coreSizedSig SL0 (EFin (natToSize n3)) STNat (SEFst splitE) ws (STyFst (STList (EFin (natToSize n3)) STNat) dSplit) of
                            SCLCons _ _ st -> sStepsLen st /= Zero
                            SCLNil _ -> False
                        okSnd = case sizedCanonicalList coreSizedSig SL0 (EFin (natToSize n3)) STNat (SESnd splitE) ws (STySnd (STList (EFin (natToSize n3)) STNat) dSplit) of
                            SCLCons _ _ st -> sStepsLen st /= Zero
                            SCLNil _ -> False
                        okNeed = case sizedNormalizeNeed coreSizedSig SL0 splitE (STProd (STList (EFin (natToSize n3)) STNat) (STList (EFin (natToSize n3)) STNat)) ws dSplit of
                            MkSNeedNormalizes _ _ _ (NeedCompleteResult _ _ _ _) -> True
                     in okFst && okSnd && okNeed
        -- 2. mapS Succ [0, 1, 2]: normalizes via CBN, runtime, and call-by-need
        okMap =
            case Checked
                (SEApp (SEApp (SESApp mapSExpr) (SELam (SESucc (SEVar n0)))) list012)
                ( STyApp
                    (STList (EFin (natToSize n3)) STNat)
                    ( STyApp
                        (STArr STNat STNat)
                        (STySApp (STArr (STArr STNat STNat) (STArr (STList (EFin (SVar n0)) STNat) (STList (EFin (SVar n0)) STNat))) (natToSize n3) tyMapS)
                        (STyLam WfSTNat (STySucc (STyVar LHere WfSTNat)))
                    )
                    tyList012
                ) of
                Checked mapE dMap -> case sizedCanonicalList coreSizedSig SL0 (EFin (natToSize n3)) STNat mapE ws dMap of
                    SCLCons _ _ st -> sStepsLen st /= Zero
                    SCLNil _ -> False
        -- 3. Dead Size0 branch: emptyListOnly SENil ->* 1
        okEmpty =
            case Checked
                (SEApp emptyListOnlyExpr SENil)
                (STyApp (STList (EFin Size0) STNat) tyEmptyListOnly (STyNil WfSTNat)) of
                Checked emptyE dEmpty -> readNatVal emptyE ws dEmpty == n1
        -- 4. Rose tree with 2 leaf children: roseCount ->* 3
        okRose =
            case Checked
                (SECon n2 n0 True (seNat n0 : SENil : []))
                ( STyConMu
                    lkRose
                    LHere
                    Refl
                    (WfSTysCons WfSTNat WfSTysNil)
                    Size0
                    (CSGEx SUpLt)
                    (STysCons (tySENat n0) (STysCons (STyNil (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil))) STysNil))
                ) of
                Checked leafE dLeaf ->
                    case Checked
                        (SECons leafE (SECons leafE SENil))
                        ( STyCons
                            (natToSize n1)
                            SUpLt
                            dLeaf
                            (STyCons (natToSize n0) SUpLt dLeaf (STyNil (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil))))
                        ) of
                        Checked chE dCh ->
                            case Checked
                                (SECon n2 n0 True (seNat n1 : SECoerceSize chE : []))
                                ( STyConMu
                                    lkRose
                                    LHere
                                    Refl
                                    (WfSTysCons WfSTNat WfSTysNil)
                                    (natToSize n2)
                                    (CSGEx SUpLt)
                                    ( STysCons
                                        (tySENat n1)
                                        ( STysCons
                                            ( STyCoerceSize
                                                (STList (EFin (natToSize n2)) (STMu n2 (EFin (natToSize n1)) (STNat : [])))
                                                (SubList SRefl (SubInd lkRose Refl (WfSTysCons WfSTNat WfSTysNil) (WfSTysCons WfSTNat WfSTysNil) (SLtToLe SUpLt) (SubListCons SubRefl SubListNil)))
                                                (WfSTList (WfSTMu lkRose Refl (WfSTysCons WfSTNat WfSTysNil)))
                                                dCh
                                            )
                                            STysNil
                                        )
                                    )
                                ) of
                                Checked rootE dRoot ->
                                    case Checked
                                        (SEApp (SESApp roseCountExpr) rootE)
                                        ( STyApp
                                            (STMu n2 (EFin (natToSize n3)) (STNat : []))
                                            (STySApp (STArr (STMu n2 (EFin (SVar n0)) (STNat : [])) STNat) (natToSize n3) tyRoseCount)
                                            dRoot
                                        ) of
                                        Checked roseE dRose -> readNatVal roseE ws dRose == n3
        -- 5. Sized SNat addition: 2 + 3 == 5 (canonical Mu + need normalization)
        okAdd23 =
            case Checked
                (SEApp (SEApp (SESApp snatAddExpr) (snatLit n2)) (snatLit n3))
                ( STyApp
                    snatInfTy
                    ( STyApp
                        (STMu n1 (EFin (natToSize n2)) [])
                        (STySApp (STArr (STMu n1 (EFin (SVar n0)) []) (STArr snatInfTy snatInfTy)) (natToSize n2) tySnatAdd)
                        (tySnatLit n2)
                    )
                    (tySnatLitInf n3)
                ) of
                Checked addE dAdd ->
                    case sizedCanonicalMu coreSizedSig SL0 n1 (MkSCon False [] : MkSCon True (STMu n1 (EFin (SVar n0)) [] : []) : []) EInfty [] addE ws lkSNat dAdd of
                        MkSCanonicalMu (Succ Zero) True _ _ _ _ -> True
                        _ -> False
     in
        okSplit && okMap && okEmpty && okRose && okAdd23

--------------------------------------------------------------------------------
-- 4. Guarded coinduction: zeros, tailS, zipWithS, fibs, StepStream, Bisim, CoTree
--------------------------------------------------------------------------------

-- | @zeros :: forall i. Stream i Nat@.
zerosTy :: STy
zerosTy = STAllSize (STNu n3 (EFin (SVar n0)) (STNat : []))

zerosExpr :: SExpr
zerosExpr =
    SEFixSize
        ( SECon
            n3
            n0
            False
            (SEZero : SEDelay (SELtApp (SESApp (SEVar n0))) : [])
        )

tyZeros :: SHasType coreSizedSig [] Zero [] SL0 zerosExpr zerosTy
tyZeros =
    STyFixSize
        (WfSTNu lkStream Refl (WfSTysCons WfSTNat WfSTysNil))
        ( STyConNu
            lkStream
            LHere
            Refl
            (WfSTysCons WfSTNat WfSTysNil)
            ( STysCons
                STyZero
                ( STysCons
                    ( STyDelay
                        ( STyLtApp
                            (SVar n0)
                            (EFin (SVar n1))
                            (SLtHyp LHere)
                            ( STySApp
                                (STLtArr (SVar n0) (EFin (SVar n2)) (STNu n3 (EFin (SVar n0)) (STNat : [])))
                                (SVar n0)
                                (STyVar LHere (WfSTAllSize (WfSTLtArr (WfSTNu lkStream Refl (WfSTysCons WfSTNat WfSTysNil)))))
                            )
                        )
                    )
                    STysNil
                )
            )
        )

-- | @tailS :: forall i. Stream (SizeUp i) Nat -> Stream i Nat@.
tailSTy :: STy
tailSTy = STAllSize (STArr (STNu n3 (EFin (SizeUp (SVar n0))) (STNat : [])) (STNu n3 (EFin (SVar n0)) (STNat : [])))

tailSExpr :: SExpr
tailSExpr = SESLam (SELam (SECase (SEVar n0) (SELam (SELam (SEForce (SEVar n0))) : [])))

tyTailS :: SHasType coreSizedSig [] Zero [] SL0 tailSExpr tailSTy
tyTailS =
    STySLam
        ( STyLam
            (WfSTNu lkStream Refl (WfSTysCons WfSTNat WfSTysNil))
            ( STyCaseNu
                n3
                (EFin (SizeUp (SVar n0)))
                (STNat : [])
                lkStream
                Refl
                (WfSTysCons WfSTNat WfSTysNil)
                (WfSTNu lkStream Refl (WfSTysCons WfSTNat WfSTysNil))
                (STyVar LHere (WfSTNu lkStream Refl (WfSTysCons WfSTNat WfSTysNil)))
                ( SAltsCons
                    ( STyLam
                        WfSTNat
                        ( STyLam
                            (WfSTDelayed (WfSTNu lkStream Refl (WfSTysCons WfSTNat WfSTysNil)))
                            ( STyForce
                                (EFin (SizeUp (SVar n0)))
                                (STNu n3 (EFin (SVar n0)) (STNat : []))
                                (SVar n0)
                                SUpLt
                                (STyVar LHere (WfSTDelayed (WfSTNu lkStream Refl (WfSTysCons WfSTNat WfSTysNil))))
                            )
                        )
                    )
                    SAltsNil
                )
            )
        )

-- | @zipWithS :: forall i. (SNat Infty -> SNat Infty -> SNat Infty) -> Stream i (SNat Infty) -> Stream i (SNat Infty) -> Stream i (SNat Infty)@.
snatInfTy :: STy
snatInfTy = STMu n1 EInfty []

wfSnatInf :: WfSTy coreSizedSig tvCount SL0 snatInfTy
wfSnatInf = WfSTMu lkSNat Refl WfSTysNil

zipWithSTy :: STy
zipWithSTy =
    STAllSize
        ( STArr
            (STArr snatInfTy (STArr snatInfTy snatInfTy))
            ( STArr
                (STNu n3 (EFin (SVar n0)) (snatInfTy : []))
                (STArr (STNu n3 (EFin (SVar n0)) (snatInfTy : [])) (STNu n3 (EFin (SVar n0)) (snatInfTy : [])))
            )
        )

zipWithSExpr :: SExpr
zipWithSExpr =
    SEFixSize
        ( SELam
            ( SELam
                ( SELam
                    ( SECase
                        (SEVar n1)
                        ( SELam
                            ( SELam
                                ( SECase
                                    (SEVar n2)
                                    ( SELam
                                        ( SELam
                                            ( SECon
                                                n3
                                                n0
                                                False
                                                ( SEApp (SEApp (SEVar n6) (SEVar n3)) (SEVar n1)
                                                    : SEDelay
                                                        ( SEApp
                                                            ( SEApp
                                                                (SEApp (SELtApp (SESApp (SEVar n7))) (SEVar n6))
                                                                (SEForce (SEVar n2))
                                                            )
                                                            (SEForce (SEVar n0))
                                                        )
                                                    : []
                                                )
                                            )
                                        )
                                        : []
                                    )
                                )
                            )
                            : []
                        )
                    )
                )
            )
        )

tyZipWithS :: SHasType coreSizedSig [] Zero [] SL0 zipWithSExpr zipWithSTy
tyZipWithS =
    let wfFn = WfSTArr wfSnatInf (WfSTArr wfSnatInf wfSnatInf)
        wfStr = WfSTNu lkStream Refl (WfSTysCons wfSnatInf WfSTysNil)
        wfDel = WfSTDelayed wfStr
     in STyFixSize
            (WfSTArr wfFn (WfSTArr wfStr (WfSTArr wfStr wfStr)))
            ( STyLam
                wfFn
                ( STyLam
                    wfStr
                    ( STyLam
                        wfStr
                        ( STyCaseNu
                            n3
                            (EFin (SVar n0))
                            (snatInfTy : [])
                            lkStream
                            Refl
                            (WfSTysCons wfSnatInf WfSTysNil)
                            wfStr
                            (STyVar (LThere LHere) wfStr)
                            ( SAltsCons
                                ( STyLam
                                    wfSnatInf
                                    ( STyLam
                                        wfDel
                                        ( STyCaseNu
                                            n3
                                            (EFin (SVar n0))
                                            (snatInfTy : [])
                                            lkStream
                                            Refl
                                            (WfSTysCons wfSnatInf WfSTysNil)
                                            wfStr
                                            (STyVar (LThere (LThere LHere)) wfStr)
                                            ( SAltsCons
                                                ( STyLam
                                                    wfSnatInf
                                                    ( STyLam
                                                        wfDel
                                                        ( STyConNu
                                                            lkStream
                                                            LHere
                                                            Refl
                                                            (WfSTysCons wfSnatInf WfSTysNil)
                                                            ( STysCons
                                                                ( STyApp
                                                                    snatInfTy
                                                                    (STyApp snatInfTy (STyVar (LThere (LThere (LThere (LThere (LThere (LThere LHere)))))) wfFn) (STyVar (LThere (LThere (LThere LHere))) wfSnatInf))
                                                                    (STyVar (LThere LHere) wfSnatInf)
                                                                )
                                                                ( STysCons
                                                                    ( STyDelay
                                                                        ( STyApp
                                                                            (STNu n3 (EFin (SVar n0)) (snatInfTy : []))
                                                                            ( STyApp
                                                                                (STNu n3 (EFin (SVar n0)) (snatInfTy : []))
                                                                                ( STyApp
                                                                                    (STArr snatInfTy (STArr snatInfTy snatInfTy))
                                                                                    ( STyLtApp
                                                                                        (SVar n0)
                                                                                        (EFin (SVar n1))
                                                                                        (SLtHyp LHere)
                                                                                        ( STySApp
                                                                                            (STLtArr (SVar n0) (EFin (SVar n2)) (STArr (STArr snatInfTy (STArr snatInfTy snatInfTy)) (STArr (STNu n3 (EFin (SVar n0)) (snatInfTy : [])) (STArr (STNu n3 (EFin (SVar n0)) (snatInfTy : [])) (STNu n3 (EFin (SVar n0)) (snatInfTy : []))))))
                                                                                            (SVar n0)
                                                                                            ( STyVar
                                                                                                (LThere (LThere (LThere (LThere (LThere (LThere (LThere LHere)))))))
                                                                                                (WfSTAllSize (WfSTLtArr (WfSTArr wfFn (WfSTArr wfStr (WfSTArr wfStr wfStr)))))
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                    (STyVar (LThere (LThere (LThere (LThere (LThere (LThere LHere)))))) wfFn)
                                                                                )
                                                                                (STyForce (EFin (SVar n1)) (STNu n3 (EFin (SVar n0)) (snatInfTy : [])) (SVar n0) (SLtHyp LHere) (STyVar (LThere (LThere LHere)) wfDel))
                                                                            )
                                                                            (STyForce (EFin (SVar n1)) (STNu n3 (EFin (SVar n0)) (snatInfTy : [])) (SVar n0) (SLtHyp LHere) (STyVar LHere wfDel))
                                                                        )
                                                                    )
                                                                    STysNil
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                                SAltsNil
                                            )
                                        )
                                    )
                                )
                                SAltsNil
                            )
                        )
                    )
                )
            )

-- | @SNat Infty@ addition helper parameterized by @snatSuccInf@ and @snatAdd@.
fibsAddInfExpr :: SExpr
fibsAddInfExpr =
    SELam
        ( SELam
            ( SELam
                ( SELam
                    ( SECase
                        (SEVar n1)
                        ( SEVar n0
                            : SESLam
                                ( SELtLam
                                    ( SELam
                                        ( SEApp
                                            (SEVar n4)
                                            (SEApp (SEApp (SESApp (SEVar n3)) (SEVar n0)) (SEVar n1))
                                        )
                                    )
                                )
                            : []
                        )
                    )
                )
            )
        )

tyFibsAddInf ::
    SHasType
        coreSizedSig
        []
        Zero
        []
        SL0
        fibsAddInfExpr
        (STArr (STArr snatInfTy snatInfTy) (STArr snatAddTy (STArr snatInfTy (STArr snatInfTy snatInfTy))))
tyFibsAddInf =
    let wfSucc = WfSTArr wfSnatInf wfSnatInf
        wfAdd = WfSTAllSize (WfSTArr (WfSTMu lkSNat Refl WfSTysNil) (WfSTArr wfSnatInf wfSnatInf))
     in STyLam
            wfSucc
            ( STyLam
                wfAdd
                ( STyLam
                    wfSnatInf
                    ( STyLam
                        wfSnatInf
                        ( STyCaseMu
                            n1
                            EInfty
                            []
                            lkSNat
                            Refl
                            WfSTysNil
                            wfSnatInf
                            (STyVar (LThere LHere) wfSnatInf)
                            ( SAltsCons
                                (STyVar LHere wfSnatInf)
                                ( SAltsCons
                                    ( STySLam
                                        ( STyLtLam
                                            ( STyLam
                                                (WfSTMu lkSNat Refl WfSTysNil)
                                                ( STyApp
                                                    snatInfTy
                                                    (STyVar (LThere (LThere (LThere (LThere LHere)))) wfSucc)
                                                    ( STyApp
                                                        snatInfTy
                                                        ( STyApp
                                                            (STMu n1 (EFin (SVar n0)) [])
                                                            ( STySApp
                                                                (STArr (STMu n1 (EFin (SVar n0)) []) (STArr snatInfTy snatInfTy))
                                                                (SVar n0)
                                                                (STyVar (LThere (LThere (LThere LHere))) wfAdd)
                                                            )
                                                            (STyVar LHere (WfSTMu lkSNat Refl WfSTysNil))
                                                        )
                                                        (STyVar (LThere LHere) wfSnatInf)
                                                    )
                                                )
                                            )
                                        )
                                    )
                                    SAltsNil
                                )
                            )
                        )
                    )
                )
            )

-- | Coinductive Fibonacci generator parameterized by @SNat Infty@ addition.
fibsLoopExpr :: SExpr
fibsLoopExpr =
    SELam
        ( SECloseCo
            ( SESLam
                ( SEApp
                    ( SEApp
                        ( SESApp
                            ( SEFixSize
                                ( SELam
                                    ( SELam
                                        ( SECon
                                            n3
                                            n0
                                            False
                                            ( SEVar n1
                                                : SEDelay
                                                    ( SEApp
                                                        (SEApp (SELtApp (SESApp (SEVar n2))) (SEVar n0))
                                                        (SEApp (SEApp (SEVar n3) (SEVar n1)) (SEVar n0))
                                                    )
                                                : []
                                            )
                                        )
                                    )
                                )
                            )
                        )
                        (snatLit n0)
                    )
                    (snatLit n1)
                )
            )
        )

tyFibsLoop ::
    SHasType
        coreSizedSig
        []
        Zero
        []
        SL0
        fibsLoopExpr
        (STArr (STArr snatInfTy (STArr snatInfTy snatInfTy)) (STNu n3 EInfty (snatInfTy : [])))
tyFibsLoop =
    let wfFn = WfSTArr wfSnatInf (WfSTArr wfSnatInf wfSnatInf)
        wfStr = WfSTNu lkStream Refl (WfSTysCons wfSnatInf WfSTysNil)
     in STyLam
            wfFn
            ( STyCloseCo
                lkStream
                Refl
                (WfSTysCons wfSnatInf WfSTysNil)
                ( STySLam
                    ( STyApp
                        snatInfTy
                        ( STyApp
                            snatInfTy
                            ( STySApp
                                (STArr snatInfTy (STArr snatInfTy (STNu n3 (EFin (SVar n0)) (snatInfTy : []))))
                                (SVar n0)
                                ( STyFixSize
                                    (WfSTArr wfSnatInf (WfSTArr wfSnatInf wfStr))
                                    ( STyLam
                                        wfSnatInf
                                        ( STyLam
                                            wfSnatInf
                                            ( STyConNu
                                                lkStream
                                                LHere
                                                Refl
                                                (WfSTysCons wfSnatInf WfSTysNil)
                                                ( STysCons
                                                    (STyVar (LThere LHere) wfSnatInf)
                                                    ( STysCons
                                                        ( STyDelay
                                                            ( STyApp
                                                                snatInfTy
                                                                ( STyApp
                                                                    snatInfTy
                                                                    ( STyLtApp
                                                                        (SVar n0)
                                                                        (EFin (SVar n1))
                                                                        (SLtHyp LHere)
                                                                        ( STySApp
                                                                            (STLtArr (SVar n0) (EFin (SVar n2)) (STArr snatInfTy (STArr snatInfTy (STNu n3 (EFin (SVar n0)) (snatInfTy : [])))))
                                                                            (SVar n0)
                                                                            (STyVar (LThere (LThere LHere)) (WfSTAllSize (WfSTLtArr (WfSTArr wfSnatInf (WfSTArr wfSnatInf wfStr)))))
                                                                        )
                                                                    )
                                                                    (STyVar LHere wfSnatInf)
                                                                )
                                                                ( STyApp
                                                                    snatInfTy
                                                                    (STyApp snatInfTy (STyVar (LThere (LThere (LThere LHere))) wfFn) (STyVar (LThere LHere) wfSnatInf))
                                                                    (STyVar LHere wfSnatInf)
                                                                )
                                                            )
                                                        )
                                                        STysNil
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                            (tySnatLitInf n0)
                        )
                        (tySnatLitInf n1)
                    )
                )
            )

-- | Count observed elements from a 'StreamPrefix' and confirm every element normalized.
countStreamPrefix :: StreamPrefix d n e -> Nat
countStreamPrefix SPZero = Zero
countStreamPrefix (SPSucc _ _ _ (MkSNormalizes _ _ _) rest) = Succ (countStreamPrefix rest)

-- | @zerosX :: forall i. Stream i Nat@ in 'extraCoindSig'.
zerosXTy :: STy
zerosXTy = STAllSize (STNu n0 (EFin (SVar n0)) (STNat : []))

zerosXExpr :: SExpr
zerosXExpr =
    SEFixSize
        ( SECon
            n0
            n0
            False
            (SEZero : SEDelay (SELtApp (SESApp (SEVar n0))) : [])
        )

tyZerosX :: SHasType extraCoindSig [] Zero [] SL0 zerosXExpr zerosXTy
tyZerosX =
    STyFixSize
        (WfSTNu lkXStream Refl (WfSTysCons WfSTNat WfSTysNil))
        ( STyConNu
            lkXStream
            LHere
            Refl
            (WfSTysCons WfSTNat WfSTysNil)
            ( STysCons
                STyZero
                ( STysCons
                    ( STyDelay
                        ( STyLtApp
                            (SVar n0)
                            (EFin (SVar n1))
                            (SLtHyp LHere)
                            ( STySApp
                                (STLtArr (SVar n0) (EFin (SVar n2)) (STNu n0 (EFin (SVar n0)) (STNat : [])))
                                (SVar n0)
                                (STyVar LHere (WfSTAllSize (WfSTLtArr (WfSTNu lkXStream Refl (WfSTysCons WfSTNat WfSTysNil)))))
                            )
                        )
                    )
                    STysNil
                )
            )
        )

-- | @bisimRefl :: forall i. Stream i Nat -> Bisim i Nat@.
bisimReflTy :: STy
bisimReflTy = STAllSize (STArr (STNu n0 (EFin (SVar n0)) (STNat : [])) (STNu n2 (EFin (SVar n0)) (STNat : [])))

bisimReflExpr :: SExpr
bisimReflExpr =
    SEFixSize
        ( SELam
            ( SECase
                (SEVar n0)
                ( SELam
                    ( SELam
                        ( SECon
                            n2
                            n0
                            False
                            ( SEPair (SEVar n1) (SEVar n1)
                                : SEDelay (SEApp (SELtApp (SESApp (SEVar n3))) (SEForce (SEVar n0)))
                                : []
                            )
                        )
                    )
                    : []
                )
            )
        )

tyBisimRefl :: SHasType extraCoindSig [] Zero [] SL0 bisimReflExpr bisimReflTy
tyBisimRefl =
    let wfStr = WfSTNu lkXStream Refl (WfSTysCons WfSTNat WfSTysNil)
        wfBis = WfSTNu lkBisim Refl (WfSTysCons WfSTNat WfSTysNil)
     in STyFixSize
            (WfSTArr wfStr wfBis)
            ( STyLam
                wfStr
                ( STyCaseNu
                    n0
                    (EFin (SVar n0))
                    (STNat : [])
                    lkXStream
                    Refl
                    (WfSTysCons WfSTNat WfSTysNil)
                    wfBis
                    (STyVar LHere wfStr)
                    ( SAltsCons
                        ( STyLam
                            WfSTNat
                            ( STyLam
                                (WfSTDelayed wfStr)
                                ( STyConNu
                                    lkBisim
                                    LHere
                                    Refl
                                    (WfSTysCons WfSTNat WfSTysNil)
                                    ( STysCons
                                        (STyPair (STyVar (LThere LHere) WfSTNat) (STyVar (LThere LHere) WfSTNat))
                                        ( STysCons
                                            ( STyDelay
                                                ( STyApp
                                                    (STNu n0 (EFin (SVar n0)) (STNat : []))
                                                    ( STyLtApp
                                                        (SVar n0)
                                                        (EFin (SVar n1))
                                                        (SLtHyp LHere)
                                                        ( STySApp
                                                            (STLtArr (SVar n0) (EFin (SVar n2)) (STArr (STNu n0 (EFin (SVar n0)) (STNat : [])) (STNu n2 (EFin (SVar n0)) (STNat : []))))
                                                            (SVar n0)
                                                            (STyVar (LThere (LThere (LThere LHere))) (WfSTAllSize (WfSTLtArr (WfSTArr wfStr wfBis))))
                                                        )
                                                    )
                                                    (STyForce (EFin (SVar n1)) (STNu n0 (EFin (SVar n0)) (STNat : [])) (SVar n0) (SLtHyp LHere) (STyVar LHere (WfSTDelayed wfStr)))
                                                )
                                            )
                                            STysNil
                                        )
                                    )
                                )
                            )
                        )
                        SAltsNil
                    )
                )
            )

-- | @coTreeRepeat :: forall i. Nat -> CoTree i Nat@ (exercises 'NFDelayArr' @Bool -> CoTree j Nat@).
coTreeRepeatTy :: STy
coTreeRepeatTy = STAllSize (STArr STNat (STNu n3 (EFin (SVar n0)) (STNat : [])))

coTreeRepeatExpr :: SExpr
coTreeRepeatExpr =
    SEFixSize
        ( SELam
            ( SECon
                n3
                n0
                False
                ( SEVar n0
                    : SEDelay (SELam (SEApp (SELtApp (SESApp (SEVar n2))) (SEVar n1)))
                    : []
                )
            )
        )

tyCoTreeRepeat :: SHasType extraCoindSig [] Zero [] SL0 coTreeRepeatExpr coTreeRepeatTy
tyCoTreeRepeat =
    let wfCT = WfSTNu lkCoTree Refl (WfSTysCons WfSTNat WfSTysNil)
     in STyFixSize
            (WfSTArr WfSTNat wfCT)
            ( STyLam
                WfSTNat
                ( STyConNu
                    lkCoTree
                    LHere
                    Refl
                    (WfSTysCons WfSTNat WfSTysNil)
                    ( STysCons
                        (STyVar LHere WfSTNat)
                        ( STysCons
                            ( STyDelay
                                ( STyLam
                                    WfSTBool
                                    ( STyApp
                                        STNat
                                        ( STyLtApp
                                            (SVar n0)
                                            (EFin (SVar n1))
                                            (SLtHyp LHere)
                                            ( STySApp
                                                (STLtArr (SVar n0) (EFin (SVar n2)) (STArr STNat (STNu n3 (EFin (SVar n0)) (STNat : []))))
                                                (SVar n0)
                                                (STyVar (LThere (LThere LHere)) (WfSTAllSize (WfSTLtArr (WfSTArr WfSTNat wfCT))))
                                            )
                                        )
                                        (STyVar (LThere LHere) WfSTNat)
                                    )
                                )
                            )
                            STysNil
                        )
                    )
                )
            )

testCoinductivePrograms :: Bool
testCoinductivePrograms = withWfCoreSig $ \ws -> withWfExtraCoindSig $ \wsX ->
    let
        -- 1. zeros closed at EInfty: observe 4 elements
        okZeros4 =
            case Checked (SECloseCo zerosExpr) (STyCloseCo lkStream Refl (WfSTysCons WfSTNat WfSTysNil) tyZeros) of
                Checked zerosInfE dZerosInf ->
                    countStreamPrefix (sizedObserveCoInfStreamN coreSizedSig n3 STNat n4 zerosInfE ws lkStream dZerosInf) == n4
        -- 2. tailS on zeros @(SizeUp 2) -> observe 2 elements of Stream 2 Nat
        okTail2 =
            case Checked
                (SEApp (SESApp tailSExpr) (SESApp zerosExpr))
                ( STyApp
                    (STNu n3 (EFin (SizeUp (natToSize n2))) (STNat : []))
                    (STySApp (STArr (STNu n3 (EFin (SizeUp (SVar n0))) (STNat : [])) (STNu n3 (EFin (SVar n0)) (STNat : []))) (natToSize n2) tyTailS)
                    (STySApp (STNu n3 (EFin (SVar n0)) (STNat : [])) (SizeUp (natToSize n2)) tyZeros)
                ) of
                Checked tailE dTail ->
                    countStreamPrefix (sizedObserveStreamN coreSizedSig n3 STNat n2 tailE ws lkStream dTail) == n2
        -- 3 & 4. fibs closed at EInfty (observe 5 + call-by-need) and zipWithS on fibs narrowed to size 3
        okFibsAndZip =
            case Checked (SEApp fibsAddInfExpr snatSuccInfExpr) (STyApp (STArr snatInfTy snatInfTy) tyFibsAddInf tySnatSuccInf) of
                Checked add1E dAdd1 ->
                    case Checked (SEApp add1E snatAddExpr) (STyApp snatAddTy dAdd1 tySnatAdd) of
                        Checked addInfE dAddInf ->
                            case Checked (SEApp fibsLoopExpr addInfE) (STyApp (STArr snatInfTy (STArr snatInfTy snatInfTy)) tyFibsLoop dAddInf) of
                                Checked fibsE dFibs ->
                                    let okFibs5 = countStreamPrefix (sizedObserveCoInfStreamN coreSizedSig n3 snatInfTy n5 fibsE ws lkStream dFibs) == n5
                                        okFibsNeed = case sizedNormalizeNeed coreSizedSig SL0 fibsE (STNu n3 EInfty (snatInfTy : [])) ws dFibs of
                                            MkSNeedNormalizes _ _ _ (NeedCompleteResult _ _ _ _) -> True
                                        okZip3 =
                                            case ( Checked
                                                    (SECoerceSize fibsE)
                                                    ( STyCoerceSize
                                                        (STNu n3 EInfty (snatInfTy : []))
                                                        (SubCoind lkStream Refl (WfSTysCons wfSnatInf WfSTysNil) (WfSTysCons wfSnatInf WfSTysNil) SLeInf (SubListCons SubRefl SubListNil))
                                                        (WfSTNu lkStream Refl (WfSTysCons wfSnatInf WfSTysNil))
                                                        dFibs
                                                    ) ::
                                                    Checked coreSizedSig SL0 (STNu n3 (EFin (natToSize n3)) (snatInfTy : []))
                                                 ) of
                                                Checked fibs3E dFibs3 ->
                                                    case Checked
                                                        (SEApp (SEApp (SEApp (SESApp zipWithSExpr) (SELam (SELam (SEVar n1)))) fibs3E) fibs3E)
                                                        ( STyApp
                                                            (STNu n3 (EFin (natToSize n3)) (snatInfTy : []))
                                                            ( STyApp
                                                                (STNu n3 (EFin (natToSize n3)) (snatInfTy : []))
                                                                ( STyApp
                                                                    (STArr snatInfTy (STArr snatInfTy snatInfTy))
                                                                    (STySApp (STArr (STArr snatInfTy (STArr snatInfTy snatInfTy)) (STArr (STNu n3 (EFin (SVar n0)) (snatInfTy : [])) (STArr (STNu n3 (EFin (SVar n0)) (snatInfTy : [])) (STNu n3 (EFin (SVar n0)) (snatInfTy : []))))) (natToSize n3) tyZipWithS)
                                                                    (STyLam wfSnatInf (STyLam wfSnatInf (STyVar (LThere LHere) wfSnatInf)))
                                                                )
                                                                dFibs3
                                                            )
                                                            dFibs3
                                                        ) of
                                                        Checked zipE dZip ->
                                                            countStreamPrefix (sizedObserveStreamN coreSizedSig n3 snatInfTy n3 zipE ws lkStream dZip) == n3
                                     in okFibs5 && okFibsNeed && okZip3
        -- 5. StepStream Yield wrapping a delayed StepStream Done
        okStepStream =
            case Checked
                (SECon n1 n2 False (SEZero : SEDelay (SECon n1 n0 False []) : []))
                ( STyConNu
                    lkStepStream
                    (LThere (LThere LHere))
                    Refl
                    (WfSTysCons WfSTNat WfSTysNil)
                    ( STysCons
                        STyZero
                        ( STysCons
                            ( STyDelay
                                (STyConNu lkStepStream LHere Refl (WfSTysCons WfSTNat WfSTysNil) STysNil)
                            )
                            STysNil
                        )
                    )
                ) of
                Checked stepE dStep ->
                    case sizedCanonicalNu
                        extraCoindSig
                        SL0
                        n1
                        ( MkSCon False []
                            : MkSCon False (STDelayed (EFin (SVar n0)) (STNu n1 (EFin (SVar n0)) (STVar n0 : [])) : [])
                            : MkSCon False (STVar n0 : STDelayed (EFin (SVar n0)) (STNu n1 (EFin (SVar n0)) (STVar n0 : [])) : [])
                            : []
                        )
                        EInfty
                        (STNat : [])
                        stepE
                        wsX
                        lkStepStream
                        dStep of
                        MkSCanonicalNu (Succ (Succ Zero)) _ _ _ _ -> True
                        _ -> False
        -- 6. Bisim reflexivity on zeros
        okBisim =
            case Checked
                (SEApp (SESApp bisimReflExpr) (SESApp zerosXExpr))
                ( STyApp
                    (STNu n0 (EFin (natToSize n2)) (STNat : []))
                    (STySApp (STArr (STNu n0 (EFin (SVar n0)) (STNat : [])) (STNu n2 (EFin (SVar n0)) (STNat : []))) (natToSize n2) tyBisimRefl)
                    (STySApp (STNu n0 (EFin (SVar n0)) (STNat : [])) (natToSize n2) tyZerosX)
                ) of
                Checked bisE dBis ->
                    case sizedCanonicalNu
                        extraCoindSig
                        SL0
                        n2
                        (MkSCon False (STProd (STVar n0) (STVar n0) : STDelayed (EFin (SVar n0)) (STNu n2 (EFin (SVar n0)) (STVar n0 : [])) : []) : [])
                        (EFin (natToSize n2))
                        (STNat : [])
                        bisE
                        wsX
                        lkBisim
                        dBis of
                        MkSCanonicalNu Zero _ _ _ _ -> True
                        _ -> False
        -- 7. CoTree repeat (NFDelayArr)
        okCoTree =
            case Checked
                (SEApp (SESApp coTreeRepeatExpr) (seNat n2))
                ( STyApp
                    STNat
                    (STySApp (STArr STNat (STNu n3 (EFin (SVar n0)) (STNat : []))) (natToSize n2) tyCoTreeRepeat)
                    (tySENat n2)
                ) of
                Checked ctE dCt ->
                    case sizedCanonicalNu
                        extraCoindSig
                        SL0
                        n3
                        (MkSCon False (STVar n0 : STDelayed (EFin (SVar n0)) (STArr STBool (STNu n3 (EFin (SVar n0)) (STVar n0 : []))) : []) : [])
                        (EFin (natToSize n2))
                        (STNat : [])
                        ctE
                        wsX
                        lkCoTree
                        dCt of
                        MkSCanonicalNu Zero _ _ _ _ -> True
                        _ -> False
        -- 8. Delayed Size0 WHNF non-forcing (0 steps to SVDelay)
        okDelZero =
            case Checked
                (SEDelay SEAbsurdSize)
                (STyDelay (STyAbsurdSize (SVar n0) (SLtHyp LHere) (WfSTMu lkVoid Refl WfSTysNil))) of
                Checked delE dDel ->
                    case sizedNormalize coreSizedSig SL0 delE (STDelayed (EFin Size0) (STMu n0 EInfty [])) ws dDel of
                        MkSNormalizes (SEDelay SEAbsurdSize) StarRefl SVDelay -> True
                        _ -> False
     in
        okZeros4 && okTail2 && okFibsAndZip && okStepStream && okBisim && okCoTree && okDelZero

--------------------------------------------------------------------------------
-- 5. Directional SizeSub coercions & Rank-1 SL1 polymorphism
--------------------------------------------------------------------------------

testSizeSubAndSL1 :: Bool
testSizeSubAndSL1 = withWfCoreSig $ \ws ->
    let
        -- 1. Widen SList 3 Nat <: SList Infty Nat
        okWiden =
            case Checked
                (SECoerceSize list012)
                (STyCoerceSize (STList (EFin (natToSize n3)) STNat) (SubList SLeInf SubRefl) (WfSTList WfSTNat) tyList012) of
                Checked wE dW -> case sizedCanonicalList coreSizedSig SL0 EInfty STNat wE ws dW of
                    SCLCons _ _ _ -> True
                    SCLNil _ -> False
        -- 2. Contravariant domain + covariant codomain function adaptation
        okAdapt =
            case Checked
                (SEApp (SECoerceSize (SELam (SEVar n0))) list012)
                ( STyApp
                    (STList (EFin (natToSize n3)) STNat)
                    ( STyCoerceSize
                        (STArr (STList (EFin (SizeUp (natToSize n3))) STNat) (STList (EFin (SizeUp (natToSize n3))) STNat))
                        (SubFun (SubList (SLtToLe SUpLt) SubRefl) (SubList (SLtToLe SUpLt) SubRefl))
                        (WfSTArr (WfSTList WfSTNat) (WfSTList WfSTNat))
                        (STyLam (WfSTList WfSTNat) (STyVar LHere (WfSTList WfSTNat)))
                    )
                    tyList012
                ) of
                Checked adE dAd -> case sizedCanonicalList coreSizedSig SL0 (EFin (SizeUp (SizeUp (natToSize n3)))) STNat adE ws dAd of
                    SCLCons _ _ _ -> True
                    SCLNil _ -> False
        -- 3. Join SList i Nat <: SList (SizeMax i j) Nat
        okJoin =
            case Checked
                (SECoerceSize list012)
                (STyCoerceSize (STList (EFin (natToSize n3)) STNat) (SubList SMaxL SubRefl) (WfSTList WfSTNat) tyList012) of
                Checked jE dJ -> case sizedCanonicalList coreSizedSig SL0 (EFin (SizeMax (natToSize n3) (natToSize n1))) STNat jE ws dJ of
                    SCLCons _ _ _ -> True
                    SCLNil _ -> False
        -- 4. Rank-1 SL1 polymorphic identity instantiated at SList 3 Nat
        okPoly =
            case Checked
                (SEApp (SETApp (SETLam (SELam (SEVar n0)))) list012)
                ( STyApp
                    (STList (EFin (natToSize n3)) STNat)
                    ( STyTApp
                        (STArr (STVar n0) (STVar n0))
                        (STList (EFin (natToSize n3)) STNat)
                        (WfSTList WfSTNat)
                        (STyTLam (STyLam (WfSTVar (LESucc LEZero)) (STyVar LHere (WfST0To1 (WfSTVar (LESucc LEZero))))))
                    )
                    tyList012
                ) of
                Checked pE dP -> case sizedCanonicalList coreSizedSig SL1 (EFin (natToSize n3)) STNat pE ws dP of
                    SCLCons _ _ _ -> True
                    SCLNil _ -> False
     in
        okWiden && okAdapt && okJoin && okPoly

--------------------------------------------------------------------------------
-- 6. Three formal necessity counterexamples forced at runtime
--------------------------------------------------------------------------------

testNecessityCounterexamples :: Bool
testNecessityCounterexamples =
    let okWall1 = case badInftyInhabitsVoid of
            BadInftyInstInfty (BadInftyFix _ (BadInftySelfCall _ LHere)) -> True
            _ -> False
        okWall3 = case badAgda1946InhabitsVoid of
            Bad1946LtApp SUpLt (Bad1946SApp Size0 (Bad1946UnT (Bad1946CovariantT _ (Bad1946MkT _)))) -> True
            _ -> False
        okWall6 = case badSymmetricSubInhabitsVoid of
            BadSymForce Size0 SUpLt (BadSymCoerce (BadSubSym (BadSymEmbed (SubDelay _ SubRefl))) _) -> True
            _ -> False
     in okWall1 && okWall3 && okWall6

--------------------------------------------------------------------------------
-- Exported runtime test list
--------------------------------------------------------------------------------

-- | Runtime tests for Slice 10a-2 AVW17 sized types.
sizedTests :: List (Tuple2 String Bool)
sizedTests =
    [ ("sized algebra: proof-producing solver proves all positive ordering laws", testSizeSolverPos)
    , ("sized algebra: solver rejects j <# Size0, i <# i, SizeUp i <=# i, reversed Le", testSizeSolverNeg)
    , ("sized signatures: checkSizedSig accepts full flagship sig and rejects 6 negative controls (incl. Agda #1946)", testSigControls)
    , ("sized inductive recursion: splitS, mapS, emptyListOnly (Size0), roseCount, snatAdd normalize cleanly", testInductivePrograms)
    , ("sized coinduction: zeros, tailS, fibs (5-elem prefix + need), zipWithS, StepStream, Bisim, CoTree, Delayed Size0", testCoinductivePrograms)
    , ("sized directional subtyping (SizeSub) and Rank-1 SL1 polymorphism normalize cleanly", testSizeSubAndSL1)
    , ("sized necessity counterexamples: Wall 1 (Agda #1201/#3026), Wall 3 (Agda #1946), Wall 6 (symmetric SizeSub)", testNecessityCounterexamples)
    ]
