{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and compile-time tests for Milestone 5b verified combinator
compilation ("DHCore.Dep.Comb" and "DHCore.Dep.Comb.*"):

  * MicroHs Scott constructor combinator identities (@I, K, A, U, P, J, O, K2,
    K3, K4@) verified at compile time via @(:~:)@ 'Refl'.
  * CakeML-style one-by-one combinator elimination basis invariants and
    two-way reflection ('lowerToSKIBCYAdequacy', 'elimOpForwardProbe',
    'elimOpJoinProbe').
  * Barker Iota 5-, 9-, and 11-step head derivations and Takahashi confluence
    ('iotaConfluentR', 'iotaNFUnique').
  * End-to-end typed Dependent Core ('StepsTo') and call-by-need
    ('NeedStepsTo', composing Milestone 5a + 5b) compilation to both the full
    20-combinator MicroHs basis and pure 1-combinator Barker Iota trees on
    @Bool@ (@not True@, @not False@, shared thunk) and recursive Peano @Nat@
    (@plus 1 2 -> 3@ via 'EFix' and 'iotaNatReadback').
-}
module DepComb (
    combTests,
    scottUnitIsI,
    scottFalseIsK,
    scottTrueIsA,
    scottBoxLamIsU,
    scottPairLamIsP,
    scottSuccLamIsJ,
    scottConsLamIsO,
    scottC3IsK2,
    scottC4IsK3,
    scottC5IsK4,
) where

import DHCore.Arith (LTNat)
import DHCore.Dep.Check (Checked (..), checkClosed, checkedRolesOf, wfSig)
import DHCore.Dep.Comb (
    IotaNat (..),
    ScottNatValue (..),
    VerifiedIota (..),
    VerifiedIotaHalt (..),
    VerifiedIotaTotal (..),
    VerifiedMhs (..),
    compileCheckedIota,
    compileCheckedIotaHalt,
    compileCheckedIotaTotal,
    compileCheckedMhs,
    compileIota (..),
    compileIotaClosedPure,
    compileIotaHalt (..),
    compileIotaHaltClosedPure,
    compileIotaPure,
    compileIotaTotal (..),
    compileIotaTotalClosedPure,
    compileIotaViaSK (..),
    compileIotaViaSKPure,
    compileMhs (..),
    compileMhsBasis,
    compileSK (..),
    compileSKBasis,
    compileSKI (..),
    compileSKIBasis,
    compileSKIY (..),
    compileSKIYBasis,
    decidePureRTerm,
    iotaBoolIff,
    iotaNatReadback,
    iotaNatUnique,
    mhsBoolIff,
    needToIotaCon,
    needToMhsCon,
    typedToIotaCon,
    typedToIotaHaltFalseDiverges,
    typedToIotaHaltIff,
    typedToIotaHaltTrueHead,
    typedToIotaTotalIff,
    typedToIotaViaSKCon,
    typedToMhsCon,
    verifiedIotaCon,
    verifiedIotaHaltFalseDiverges,
    verifiedIotaHaltIff,
    verifiedIotaTotalIff,
    verifiedMhsBoolIff,
    verifiedMhsCon,
 )
import DHCore.Dep.Comb.Confluence (
    CombHeadStep (..),
    CombHeadStepsTo,
 )
import DHCore.Dep.Comb.Elim (
    InBasis (..),
    elimOpForwardProbe,
    elimOpJoinProbe,
    lowerToSKIBCYAdequacy,
    specC,
    specY,
 )
import DHCore.Dep.Comb.Iota (
    ClosedPureIota (..),
    IotaHeadStepsTo,
    IotaStep (..),
    IotaStepsTo,
    PureIota (..),
    iotaConfluentR,
    iotaIHeadRed,
    iotaKHeadRed,
    iotaNFIota,
    iotaNFUnique,
    iotaOmegaClosedPure,
    iotaOmegaDiverges,
    iotaOmegaNotIota,
    iotaSHeadRed,
 )
import DHCore.Dep.Comb.IotaSyntax (IotaTerm (..), iotaSIIOf (..))
import DHCore.Dep.Comb.Lambda (LTerm (..), conCount (..), rtermToLam (..), scottCon (..))
import DHCore.Dep.Comb.Scott (PureRTerm (..))
import DHCore.Dep.Comb.Syntax (
    CombOp (..),
    CombTerm (..),
    appProbesC (..),
    compileOpt (..),
    defOf (..),
    elimC (..),
    elimY (..),
 )
import DHCore.Dep.Env (
    CheckedDefs (..),
    CheckedExt (..),
    EnvMode (Complete),
    TransparentExt (..),
    extendCheckedIn,
    extendTransparentIn,
 )
import DHCore.Dep.EraseThm.CallByNeed (
    Answer (..),
    NeedCtx (..),
    NeedCtxReady (..),
    NeedStep (..),
    NeedStepsTo,
    SameHead (..),
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (RValue (..), eraseTerm (..))
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.LocalContext (WfCtx (..))
import DHCore.Dep.Prim (Binary (..), PrimLit (..), Signed (..))
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Lookup (..), Sig, Slot (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax (Expr (..), MatchFlag (..), SlotTag (..), TermMode (..), Ty (..))
import Data.Decision (Iff (..))
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starSingle)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

n0, n1, n2, n3, n4, n5, n20 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3
n5 = Succ n4
n20 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))

--------------------------------------------------------------------------------
-- Part 1: Compile-time MicroHs Scott combinator identities (all 10 special cases)
--------------------------------------------------------------------------------

-- | 1-constructor nullary Scott value compiles to @I@.
scottUnitIsI :: compileOpt (scottCon (Succ Zero) Zero []) :~: CComb CI
scottUnitIsI = Refl

-- | 2-constructor tag 0 (@False@ / @Z@) compiles to @K@.
scottFalseIsK :: compileOpt (scottCon (Succ (Succ Zero)) Zero []) :~: CComb CK
scottFalseIsK = Refl

-- | 2-constructor tag 1 (@True@) compiles to @A@.
scottTrueIsA :: compileOpt (scottCon (Succ (Succ Zero)) (Succ Zero) []) :~: CComb CA
scottTrueIsA = Refl

-- | 1-constructor 1-field builder @\x f. f x@ compiles to @U@.
scottBoxLamIsU :: compileOpt (LLam (scottCon (Succ Zero) Zero [LVar Zero])) :~: CComb CU
scottBoxLamIsU = Refl

-- | 1-constructor 2-field builder @\x y f. f x y@ compiles to @P@.
scottPairLamIsP :: compileOpt (LLam (LLam (scottCon (Succ Zero) Zero [LVar (Succ Zero), LVar Zero]))) :~: CComb CP
scottPairLamIsP = Refl

-- | 2-constructor 1-field builder @\x z s. s x@ (@Succ@) compiles to @J@.
scottSuccLamIsJ :: compileOpt (LLam (scottCon (Succ (Succ Zero)) (Succ Zero) [LVar Zero])) :~: CComb CJ
scottSuccLamIsJ = Refl

-- | 2-constructor 2-field builder @\x y n c. c x y@ (@Cons@) compiles to @O@.
scottConsLamIsO :: compileOpt (LLam (LLam (scottCon (Succ (Succ Zero)) (Succ Zero) [LVar (Succ Zero), LVar Zero]))) :~: CComb CO
scottConsLamIsO = Refl

-- | 3-constructor tag 0 compiles to @K2@.
scottC3IsK2 :: compileOpt (scottCon (Succ (Succ (Succ Zero))) Zero []) :~: CComb CK2
scottC3IsK2 = Refl

-- | 4-constructor tag 0 compiles to @K3@.
scottC4IsK3 :: compileOpt (scottCon (Succ (Succ (Succ (Succ Zero)))) Zero []) :~: CComb CK3
scottC4IsK3 = Refl

-- | 5-constructor tag 0 compiles to @K4@.
scottC5IsK4 :: compileOpt (scottCon (Succ (Succ (Succ (Succ (Succ Zero))))) Zero []) :~: CComb CK4
scottC5IsK4 = Refl

--------------------------------------------------------------------------------
-- Part 2: Small test signature (Bool at 0, Nat at 1) and helper witnesses
--------------------------------------------------------------------------------

sigBoolNat :: Sig
sigBoolNat =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]
    ]

boolTy :: Ty
boolTy = TCon Zero

natTy :: Ty
natTy = TCon (Succ Zero)

unmatchTy :: Ty
unmatchTy = TTm (EMatch Unmatchable)

falseE :: Expr
falseE = ECon Zero Zero [] [] [] [] []

trueE :: Expr
trueE = ECon Zero (Succ Zero) [] [] [] [] []

zE :: Expr
zE = ECon (Succ Zero) Zero [] [] [] [] []

sE :: Expr -> Expr
sE x = ECon (Succ Zero) (Succ Zero) [] [TagTm] [] [] [x]

notE :: Expr
notE = ELam ModeP TMultMany boolTy (ECase TMultMany (EVar Zero) boolTy [trueE, falseE])

-- | @plus = fix (\p x y. case x of { Z -> y; S n -> S (p n y) })@.
plusE :: Expr
plusE =
    EFix
        (TArr ModeP unmatchTy TMultMany natTy (TArr ModeP unmatchTy TMultMany natTy natTy))
        ( ELam
            ModeP
            TMultMany
            natTy
            ( ELam
                ModeP
                TMultMany
                natTy
                ( ECase
                    TMultMany
                    (EVar (Succ Zero))
                    natTy
                    [ EVar Zero
                    , ELam ModeP TMultMany natTy (sE (EApp (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar Zero)) (EVar (Succ Zero))))
                    ]
                )
            )
        )

combHeadLen :: CombHeadStepsTo a b -> Nat
combHeadLen StarRefl = Zero
combHeadLen (StarStep _ rest) = Succ (combHeadLen rest)

iotaHeadLen :: IotaHeadStepsTo a b -> Nat
iotaHeadLen StarRefl = Zero
iotaHeadLen (StarStep _ rest) = Succ (iotaHeadLen rest)

iotaLen :: IotaStepsTo a b -> Nat
iotaLen StarRefl = Zero
iotaLen (StarStep _ rest) = Succ (iotaLen rest)

inBasisSize :: InBasis ops t -> Nat
inBasisSize IBVar = Succ Zero
inBasisSize (IBComb _) = Succ Zero
inBasisSize IBProbe = Succ Zero
inBasisSize (IBApp f a) = Succ (plusN (inBasisSize f) (inBasisSize a))

pureIotaLeaves :: PureIota t -> Nat
pureIotaLeaves PIIota = Succ Zero
pureIotaLeaves PIProbe = Zero
pureIotaLeaves (PIApp f a) = plusN (pureIotaLeaves f) (pureIotaLeaves a)

closedPureLeaves :: ClosedPureIota t -> Nat
closedPureLeaves CPIIota = Succ Zero
closedPureLeaves (CPIApp f a) = plusN (closedPureLeaves f) (closedPureLeaves a)

plusN :: Nat -> Nat -> Nat
plusN Zero n = n
plusN (Succ m) n = Succ (plusN m n)

natEq :: Nat -> Nat -> Bool
natEq Zero Zero = True
natEq (Succ m) (Succ n) = natEq m n
natEq _ _ = False

-- | Decide 'PureRTerm' using the kernel's total decision procedure.
checkPure :: foreach (r :: RTerm) -> Maybe (PureRTerm r)
checkPure = decidePureRTerm

--------------------------------------------------------------------------------
-- Part 3: Proof-carrying runtime tests
--------------------------------------------------------------------------------

-- | Verify all 10 MicroHs Scott constructor combinators at runtime and compile time.
testMicroHsScottCombinators :: Bool
testMicroHsScottCombinators =
    case (scottUnitIsI, scottFalseIsK, scottTrueIsA, scottBoxLamIsU, scottPairLamIsP, scottSuccLamIsJ, scottConsLamIsO, scottC3IsK2, scottC4IsK3, scottC5IsK4) of
        (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
            compileOpt (rtermToLam sigBoolNat (eraseTerm falseE)) == CComb CK
                && compileOpt (rtermToLam sigBoolNat (eraseTerm trueE)) == CComb CA

-- | Verify CakeML 18-pass lowering, two-way reflection across 14 passes, and C/Y passes.
testCakeMLElimAndReflection :: Bool
testCakeMLElimAndReflection =
    let k4Ok = case lowerToSKIBCYAdequacy (appProbesC (CComb CK4) (Succ (Succ (Succ (Succ (Succ Zero)))))) of
            Iff fwd bwd ->
                let skibcyHs = fwd (starSingle CHK4)
                    mhsHs = bwd skibcyHs
                 in combHeadLen skibcyHs /= Zero && combHeadLen mhsHs == n1
        cOk =
            let cHs :: CombHeadStepsTo (CApp (CApp (CApp (CComb CC) (CComb CK)) (CProbe (Succ Zero))) (CProbe Zero)) (CProbe Zero)
                cHs = StarStep CHC (StarStep CHK StarRefl)
                cLowered = elimOpForwardProbe CC (defOf CC) specC cHs
             in combHeadLen cLowered /= Zero
                    && elimC (CApp (CApp (CApp (CComb CC) (CComb CK)) (CProbe n1)) (CProbe n0))
                        /= CApp (CApp (CApp (CComb CC) (CComb CK)) (CProbe n1)) (CProbe n0)
        yOk =
            let yHs :: CombHeadStepsTo (CApp (CComb CY) (CApp (CComb CK) (CProbe Zero))) (CProbe Zero)
                yHs = StarStep CHY (StarStep CHK StarRefl)
                yLowered =
                    elimOpJoinProbe
                        CY
                        (defOf CY)
                        specY
                        (CApp (CComb CY) (CApp (CComb CK) (CProbe Zero)))
                        yHs
             in combHeadLen yLowered /= Zero
                    && elimY (CApp (CComb CY) (CApp (CComb CK) (CProbe n0)))
                        /= CApp (CComb CY) (CApp (CComb CK) (CProbe n0))
     in k4Ok && cOk && yOk

-- | Verify Barker Iota 5-, 9-, and 11-step head derivations and Takahashi confluence.
testBarkerIotaDerivationsAndConfluence :: Bool
testBarkerIotaDerivationsAndConfluence =
    let iOk = natEq (iotaHeadLen (iotaIHeadRed @(IProbe Zero))) n5
        kOk = natEq (iotaHeadLen iotaKHeadRed) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
        sOk = natEq (iotaHeadLen iotaSHeadRed) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
        -- Diamond peak on (K (I probe0)) probe1: outer K vs inner I under left arg.
        leftSteps = StarStep IStepK (StarStep IStepI StarRefl)
        rightSteps = StarStep (IAppL (IAppR IStepI)) (StarStep IStepK StarRefl)
        confOk = case iotaConfluentR (IApp (IApp IK (IApp II (IProbe Zero))) (IProbe (Succ Zero))) leftSteps rightSteps of
            MkJoin jl jr ->
                natEq (iotaLen jl) Zero
                    && natEq (iotaLen jr) Zero
                    && case iotaNFUnique (IApp (IApp IK (IApp II (IProbe Zero))) (IProbe (Succ Zero))) leftSteps rightSteps of
                        Refl -> True
     in iOk && kOk && sOk && confOk

-- | Match a nullary @Bool@ constructor @ECon Zero i [] [] [] [] []@ one constructor level at a time.
data BoolConView (e :: Expr) where
    BCFalse :: BoolConView (ECon Zero Zero [] [] [] [] [])
    BCTrue :: BoolConView (ECon Zero (Succ Zero) [] [] [] [] [])

matchBoolCon :: foreach (e :: Expr) -> Maybe (BoolConView e)
matchBoolCon (ECon d i ts ord exs cos fs) = case d of
    Zero -> case ts of
        [] -> case ord of
            [] -> case exs of
                [] -> case cos of
                    [] -> case fs of
                        [] -> case i of
                            Zero -> Just BCFalse
                            Succ i' -> case i' of
                                Zero -> Just BCTrue
                                Succ _ -> Nothing
                        _ -> Nothing
                    _ -> Nothing
                _ -> Nothing
            _ -> Nothing
        _ -> Nothing
    Succ _ -> Nothing
matchBoolCon _ = Nothing

-- | Match a Peano @Nat@ constructor value (@Z@ or @S e1@) one constructor level at a time.
data NatConView (e :: Expr) where
    NCZero :: NatConView (ECon (Succ Zero) Zero [] [] [] [] [])
    NCSucc :: foreach (m :: Expr) -> NatConView (ECon (Succ Zero) (Succ Zero) [] [TagTm] [] [] [m])

matchNatCon :: foreach (e :: Expr) -> Maybe (NatConView e)
matchNatCon (ECon d i ts ord exs cos fs) = case d of
    Succ d' -> case d' of
        Zero -> case ts of
            [] -> case exs of
                [] -> case cos of
                    [] -> case i of
                        Zero -> case ord of
                            [] -> case fs of
                                [] -> Just NCZero
                                _ -> Nothing
                            _ -> Nothing
                        Succ i' -> case i' of
                            Zero -> case ord of
                                t : ord' -> case t of
                                    TagTm -> case ord' of
                                        [] -> case fs of
                                            m : fs' -> case fs' of
                                                [] -> Just (NCSucc m)
                                                _ -> Nothing
                                            [] -> Nothing
                                        _ -> Nothing
                                    _ -> Nothing
                                [] -> Nothing
                            Succ _ -> Nothing
                    _ -> Nothing
                _ -> Nothing
            _ -> Nothing
        Succ _ -> Nothing
    Zero -> Nothing
matchNatCon _ = Nothing

-- | Verify end-to-end typed Core -> MicroHs and Barker Iota on @not True@ and @not False@.
testTypedNotBoolToMhsAndIota :: Bool
testTypedNotBoolToMhsAndIota =
    let checkExpr ::
            foreach (sig :: Sig) (expr :: Expr) (expectedTag :: Nat) ->
            conCount sig (Succ Zero) :~: Succ (Succ Zero) ->
            LTNat expectedTag (Succ (Succ Zero)) ->
            Bool
        checkExpr sig expr expectedTag eqCnt lt =
            case checkClosed sig expr of
                Just (Checked ws _ ht) -> case checkPure (eraseTerm expr) of
                    Just pe -> case eval sig ws n20 expr ht of
                        Evaluated v steps _ _ -> case matchBoolCon v of
                            Just BCFalse -> case expectedTag of
                                Zero ->
                                    let mhsHs = typedToMhsCon sig ws expr v (Succ Zero) Zero (Succ Zero) ht pe steps Refl eqCnt lt
                                        iotaHs = typedToIotaCon sig ws expr v (Succ Zero) Zero (Succ Zero) ht pe steps Refl eqCnt lt
                                        iotaSkHs = typedToIotaViaSKCon sig ws expr v (Succ Zero) Zero (Succ Zero) ht pe steps Refl eqCnt lt
                                        okMhsIff = case mhsBoolIff @_ @Zero sig ws expr v (Succ Zero) Zero ht pe steps Refl eqCnt lt of
                                            Iff mhsFwd mhsBwd -> case mhsBwd (mhsFwd Refl) of Refl -> True
                                        okIotaIff = case iotaBoolIff @_ @Zero sig ws expr v (Succ Zero) Zero ht pe steps Refl eqCnt lt of
                                            Iff iotaFwd iotaBwd -> case iotaBwd (iotaFwd Refl) of Refl -> True
                                        okBasis =
                                            inBasisSize (compileMhsBasis sig expr) /= Zero
                                                && inBasisSize (compileSKIYBasis sig expr) /= Zero
                                                && inBasisSize (compileSKIBasis sig expr) /= Zero
                                                && inBasisSize (compileSKBasis sig expr) /= Zero
                                                && pureIotaLeaves (compileIotaPure sig expr) /= Zero
                                                && pureIotaLeaves (compileIotaViaSKPure sig expr) /= Zero
                                     in combHeadLen mhsHs /= Zero
                                            && iotaHeadLen iotaHs /= Zero
                                            && iotaHeadLen iotaSkHs /= Zero
                                            && okMhsIff
                                            && okIotaIff
                                            && okBasis
                                Succ _ -> False
                            Just BCTrue -> case expectedTag of
                                Succ Zero ->
                                    let mhsHs = typedToMhsCon sig ws expr v (Succ Zero) (Succ Zero) (Succ Zero) ht pe steps Refl eqCnt lt
                                        iotaHs = typedToIotaCon sig ws expr v (Succ Zero) (Succ Zero) (Succ Zero) ht pe steps Refl eqCnt lt
                                        iotaSkHs = typedToIotaViaSKCon sig ws expr v (Succ Zero) (Succ Zero) (Succ Zero) ht pe steps Refl eqCnt lt
                                        okIotaIff = case iotaBoolIff @_ @(Succ Zero) sig ws expr v (Succ Zero) (Succ Zero) ht pe steps Refl eqCnt lt of
                                            Iff iotaFwd iotaBwd -> case iotaBwd (iotaFwd Refl) of Refl -> True
                                     in combHeadLen mhsHs /= Zero
                                            && iotaHeadLen iotaHs /= Zero
                                            && iotaHeadLen iotaSkHs /= Zero
                                            && okIotaIff
                                            && pureIotaLeaves (compileIotaPure sig expr) /= Zero
                                _ -> False
                            Nothing -> False
                        OutOfFuel _ _ _ -> False
                    Nothing -> False
                Nothing -> False
     in checkExpr
            [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
            (EApp notE trueE)
            Zero
            Refl
            (LESucc LEZero)
            && checkExpr
                [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
                (EApp notE falseE)
                (Succ Zero)
                Refl
                (LESucc (LESucc LEZero))

-- | Shared-thunk call-by-need trace (Milestone 5a) compiled end-to-end to MicroHs and Barker Iota (Milestone 5b).
testNeedSharedThunkToMhsAndIota :: Bool
testNeedSharedThunkToMhsAndIota =
    let needTrace ::
            NeedStepsTo
                (RApp (RLam (RCase (RVar Zero) [RCon (Succ Zero) Zero [] [], RVar Zero])) (RApp (RLam (RVar Zero)) (RCon (Succ Zero) (Succ Zero) [] [])))
                (RLet (RCon (Succ Zero) (Succ Zero) [] []) (RLet (RCon (Succ Zero) (Succ Zero) [] []) (RCon (Succ Zero) (Succ Zero) [] [])))
        needTrace =
            StarStep
                NBeta
                ( StarStep
                    (NForce (Is (NCCase NCHole [RCon (Succ Zero) Zero [] [], RVar Zero])) (NCRCase NCRHole) NBeta)
                    ( StarStep
                        NLiftLet
                        ( StarStep
                            (NDeref (Is (NCLetRhs NCHole (NCCase NCHole [RCon (Succ Zero) Zero [] [], RVar Zero]))) (RVCon ReadyEnd) (NCRLetRhs NCRHole (NCRCase NCRHole)))
                            ( StarStep
                                (NLetBody (NDeref (Is (NCCase NCHole [RCon (Succ Zero) Zero [] [], RVar Zero])) (RVCon ReadyEnd) (NCRCase NCRHole)))
                                ( StarStep
                                    (NLetBody (NLetBody (NCase ReadyEnd (LThere LHere))))
                                    ( StarStep
                                        (NLetBody (NDeref (Is NCHole) (RVCon ReadyEnd) NCRHole))
                                        StarRefl
                                    )
                                )
                            )
                        )
                    )
                )
        isAns = AnsLet (AnsLet (AnsVal (RVCon ReadyEnd)))
        shCon = SHLet (SHLet SHCon)
     in case checkClosed
            [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
            (EApp (ELam ModeP TMultMany (TCon Zero) (ECase TMultMany (EVar Zero) (TCon Zero) [ECon Zero Zero [] [] [] [] [], EVar Zero])) (EApp (ELam ModeP TMultMany (TCon Zero) (EVar Zero)) (ECon Zero (Succ Zero) [] [] [] [] []))) of
            Just (Checked ws _ ht) ->
                case checkPure
                    (eraseTerm (EApp (ELam ModeP TMultMany (TCon Zero) (ECase TMultMany (EVar Zero) (TCon Zero) [ECon Zero Zero [] [] [] [] [], EVar Zero])) (EApp (ELam ModeP TMultMany (TCon Zero) (EVar Zero)) (ECon Zero (Succ Zero) [] [] [] [] [])))) of
                    Just pe ->
                        let mhsHs =
                                needToMhsCon
                                    [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
                                    ws
                                    (EApp (ELam ModeP TMultMany (TCon Zero) (ECase TMultMany (EVar Zero) (TCon Zero) [ECon Zero Zero [] [] [] [] [], EVar Zero])) (EApp (ELam ModeP TMultMany (TCon Zero) (EVar Zero)) (ECon Zero (Succ Zero) [] [] [] [] [])))
                                    (RLet (RCon (Succ Zero) (Succ Zero) [] []) (RLet (RCon (Succ Zero) (Succ Zero) [] []) (RCon (Succ Zero) (Succ Zero) [] [])))
                                    (Succ Zero)
                                    (Succ Zero)
                                    (Succ Zero)
                                    ht
                                    pe
                                    needTrace
                                    isAns
                                    shCon
                                    Refl
                                    (LESucc (LESucc LEZero))
                            iotaHs =
                                needToIotaCon
                                    [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
                                    ws
                                    (EApp (ELam ModeP TMultMany (TCon Zero) (ECase TMultMany (EVar Zero) (TCon Zero) [ECon Zero Zero [] [] [] [] [], EVar Zero])) (EApp (ELam ModeP TMultMany (TCon Zero) (EVar Zero)) (ECon Zero (Succ Zero) [] [] [] [] [])))
                                    (RLet (RCon (Succ Zero) (Succ Zero) [] []) (RLet (RCon (Succ Zero) (Succ Zero) [] []) (RCon (Succ Zero) (Succ Zero) [] [])))
                                    (Succ Zero)
                                    (Succ Zero)
                                    (Succ Zero)
                                    ht
                                    pe
                                    needTrace
                                    isAns
                                    shCon
                                    Refl
                                    (LESucc (LESucc LEZero))
                         in combHeadLen mhsHs /= Zero
                                && iotaHeadLen iotaHs /= Zero
                                && pureIotaLeaves
                                    ( compileIotaPure
                                        [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
                                        (EApp (ELam ModeP TMultMany (TCon Zero) (ECase TMultMany (EVar Zero) (TCon Zero) [ECon Zero Zero [] [] [] [] [], EVar Zero])) (EApp (ELam ModeP TMultMany (TCon Zero) (EVar Zero)) (ECon Zero (Succ Zero) [] [] [] [] [])))
                                    )
                                    /= Zero
                    Nothing -> False
            Nothing -> False

-- | Recursive Scott Peano numeral readback for @(\x. S (S x)) (S Z) -> 3@ and @EFix (S Z) -> 1@ in Barker Iota.
testPeanoNatIotaReadback :: Bool
testPeanoNatIotaReadback =
    let buildNat1 ::
            foreach (sig :: Sig) (e0 :: Expr) ->
            Maybe (ScottNatValue sig (Succ (Succ Zero)) (Succ Zero) e0)
        buildNat1 sig e0 = case checkClosed sig e0 of
            Just (Checked ws0 _ ht0) -> case checkPure (eraseTerm e0) of
                Just pe0 -> case eval sig ws0 n20 e0 ht0 of
                    Evaluated v0 st0 _ _ -> case matchNatCon v0 of
                        Just (NCSucc e1) ->
                            case checkClosed sig e1 of
                                Just (Checked ws1 _ ht1) -> case checkPure (eraseTerm e1) of
                                    Just pe1 -> case eval sig ws1 n20 e1 ht1 of
                                        Evaluated v1 st1 _ _ -> case matchNatCon v1 of
                                            Just NCZero ->
                                                Just
                                                    ( SNVSucc
                                                        ht0
                                                        pe0
                                                        (Is v0)
                                                        (Is e1)
                                                        st0
                                                        Refl
                                                        (SNVZero ht1 pe1 (Is v1) st1 Refl)
                                                    )
                                            _ -> Nothing
                                        OutOfFuel _ _ _ -> Nothing
                                    Nothing -> Nothing
                                Nothing -> Nothing
                        _ -> Nothing
                    OutOfFuel _ _ _ -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        buildNat3 ::
            foreach (sig :: Sig) (e0 :: Expr) ->
            Maybe (ScottNatValue sig (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) e0)
        buildNat3 sig e0 = case checkClosed sig e0 of
            Just (Checked ws0 _ ht0) -> case checkPure (eraseTerm e0) of
                Just pe0 -> case eval sig ws0 n20 e0 ht0 of
                    Evaluated v0 st0 _ _ -> case matchNatCon v0 of
                        Just (NCSucc e1) ->
                            case checkClosed sig e1 of
                                Just (Checked ws1 _ ht1) -> case checkPure (eraseTerm e1) of
                                    Just pe1 -> case eval sig ws1 n20 e1 ht1 of
                                        Evaluated v1 st1 _ _ -> case matchNatCon v1 of
                                            Just (NCSucc e2) ->
                                                case checkClosed sig e2 of
                                                    Just (Checked ws2 _ ht2) -> case checkPure (eraseTerm e2) of
                                                        Just pe2 -> case eval sig ws2 n20 e2 ht2 of
                                                            Evaluated v2 st2 _ _ -> case matchNatCon v2 of
                                                                Just (NCSucc e3) ->
                                                                    case checkClosed sig e3 of
                                                                        Just (Checked ws3 _ ht3) -> case checkPure (eraseTerm e3) of
                                                                            Just pe3 -> case eval sig ws3 n20 e3 ht3 of
                                                                                Evaluated v3 st3 _ _ -> case matchNatCon v3 of
                                                                                    Just NCZero ->
                                                                                        Just
                                                                                            ( SNVSucc
                                                                                                ht0
                                                                                                pe0
                                                                                                (Is v0)
                                                                                                (Is e1)
                                                                                                st0
                                                                                                Refl
                                                                                                ( SNVSucc
                                                                                                    ht1
                                                                                                    pe1
                                                                                                    (Is v1)
                                                                                                    (Is e2)
                                                                                                    st1
                                                                                                    Refl
                                                                                                    ( SNVSucc
                                                                                                        ht2
                                                                                                        pe2
                                                                                                        (Is v2)
                                                                                                        (Is e3)
                                                                                                        st2
                                                                                                        Refl
                                                                                                        (SNVZero ht3 pe3 (Is v3) st3 Refl)
                                                                                                    )
                                                                                                )
                                                                                            )
                                                                                    _ -> Nothing
                                                                                OutOfFuel _ _ _ -> Nothing
                                                                            Nothing -> Nothing
                                                                        Nothing -> Nothing
                                                                _ -> Nothing
                                                            OutOfFuel _ _ _ -> Nothing
                                                        Nothing -> Nothing
                                                    Nothing -> Nothing
                                            _ -> Nothing
                                        OutOfFuel _ _ _ -> Nothing
                                    Nothing -> Nothing
                                Nothing -> Nothing
                        _ -> Nothing
                    OutOfFuel _ _ _ -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        runNat1 ::
            foreach (sig :: Sig) (e0 :: Expr) ->
            conCount sig (Succ (Succ Zero)) :~: Succ (Succ Zero) ->
            Bool
        runNat1 sig e0 eqCnt = case checkClosed sig e0 of
            Just (Checked ws _ _) -> case buildNat1 sig e0 of
                Just snv ->
                    let iotaNat1 = iotaNatReadback sig ws (Succ (Succ Zero)) eqCnt e0 snv
                        okUnique = case iotaNatUnique (compileIota sig e0) iotaNat1 iotaNat1 of
                            Refl -> True
                        okDepth = case iotaNat1 of
                            INSucc _ st1 (INZero st0) ->
                                iotaLen st1 /= Zero && iotaLen st0 /= Zero
                     in okUnique && okDepth && pureIotaLeaves (compileIotaPure sig e0) /= Zero
                Nothing -> False
            Nothing -> False
        runNat3 ::
            foreach (sig :: Sig) (e0 :: Expr) ->
            conCount sig (Succ (Succ Zero)) :~: Succ (Succ Zero) ->
            Bool
        runNat3 sig e0 eqCnt = case checkClosed sig e0 of
            Just (Checked ws _ _) -> case buildNat3 sig e0 of
                Just snv ->
                    let iotaNat3 = iotaNatReadback sig ws (Succ (Succ Zero)) eqCnt e0 snv
                        okUnique = case iotaNatUnique (compileIota sig e0) iotaNat3 iotaNat3 of
                            Refl -> True
                        okDepth = case iotaNat3 of
                            INSucc _ st1 (INSucc _ st2 (INSucc _ st3 (INZero st0))) ->
                                iotaLen st1 /= Zero && iotaLen st2 /= Zero && iotaLen st3 /= Zero && iotaLen st0 /= Zero
                     in okUnique && okDepth && pureIotaLeaves (compileIotaPure sig e0) /= Zero
                Nothing -> False
            Nothing -> False
        -- For recursive plus 1 2 via EFix, build the full certified ScottNatValue
        -- and verify PureIota compilation + type-checked iotaNatReadback witness
        -- without forcing the exponential Takahashi development of Curry's Y.
        runRecPlus ::
            foreach (sig :: Sig) (e0 :: Expr) ->
            conCount sig (Succ (Succ Zero)) :~: Succ (Succ Zero) ->
            Bool
        runRecPlus sig e0 eqCnt = case checkClosed sig e0 of
            Just (Checked ws _ _) -> case buildNat3 sig e0 of
                Just snv ->
                    let _witness :: IotaNat (Succ (Succ (Succ Zero))) (compileIota sig e0)
                        _witness = iotaNatReadback sig ws (Succ (Succ Zero)) eqCnt e0 snv
                     in inBasisSize (compileMhsBasis sig e0) /= Zero
                            && inBasisSize (compileSKIBasis sig e0) /= Zero
                            && pureIotaLeaves (compileIotaPure sig e0) /= Zero
                Nothing -> False
            Nothing -> False
        add2One = EApp (ELam ModeP TMultMany natTy (sE (sE (EVar Zero)))) (sE zE)
        fixOne = EFix natTy (sE zE)
     in runNat3
            [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
            add2One
            Refl
            && runNat1
                [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
                fixOne
                Refl
            && runRecPlus
                [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
                (EApp (EApp plusE (sE zE)) (sE (sE zE)))
                Refl

-- | Verify single-iota halt and total wrappers plus Omega divergence on @not True@ and @not False@.
testSingleIotaHaltAndTotalWrappers :: Bool
testSingleIotaHaltAndTotalWrappers =
    let n18 = plusN n5 (plusN n5 (plusN n4 n4))
        omegaOk =
            let _noIota :: IotaStepsTo (IApp (iotaSIIOf CS) (iotaSIIOf CS)) IIota -> Void
                _noIota = iotaOmegaNotIota
                _noNF :: IotaStepsTo (IApp (iotaSIIOf CS) (iotaSIIOf CS)) IIota -> Void
                _noNF st = iotaOmegaDiverges IIota st iotaNFIota
             in natEq (closedPureLeaves iotaOmegaClosedPure) n18
        checkTrue ::
            foreach (sig :: Sig) (expr :: Expr) ->
            conCount sig (Succ Zero) :~: Succ (Succ Zero) ->
            Bool
        checkTrue sig expr eqCnt = case checkClosed sig expr of
            Just (Checked ws _ ht) -> case decidePureRTerm (eraseTerm expr) of
                Just pe -> case eval sig ws n20 expr ht of
                    Evaluated v steps _ _ -> case matchBoolCon v of
                        Just BCTrue ->
                            let haltHead = typedToIotaHaltTrueHead sig ws expr v (Succ Zero) ht pe steps Refl eqCnt
                                haltIffOk = case typedToIotaHaltIff sig ws expr v (Succ Zero) (Succ Zero) ht pe steps Refl eqCnt (LESucc (LESucc LEZero)) of
                                    Iff fwd bwd -> case bwd (fwd Refl) of Refl -> iotaLen (fwd Refl) /= Zero
                                totalIffOk = case typedToIotaTotalIff sig ws expr v (Succ Zero) (Succ Zero) ht pe steps Refl eqCnt (LESucc (LESucc LEZero)) of
                                    (Iff fwdT bwdT, Iff _ _bwdF) ->
                                        case bwdT (fwdT Refl) of Refl -> iotaLen (fwdT Refl) /= Zero
                                closedOk =
                                    closedPureLeaves (compileIotaClosedPure sig expr) /= Zero
                                        && closedPureLeaves (compileIotaHaltClosedPure sig expr) /= Zero
                                        && closedPureLeaves (compileIotaTotalClosedPure sig expr) /= Zero
                             in iotaHeadLen haltHead /= Zero && haltIffOk && totalIffOk && closedOk
                        _ -> False
                    OutOfFuel _ _ _ -> False
                Nothing -> False
            Nothing -> False
        checkFalse ::
            foreach (sig :: Sig) (expr :: Expr) ->
            conCount sig (Succ Zero) :~: Succ (Succ Zero) ->
            Bool
        checkFalse sig expr eqCnt = case checkClosed sig expr of
            Just (Checked ws _ ht) -> case decidePureRTerm (eraseTerm expr) of
                Just pe -> case eval sig ws n20 expr ht of
                    Evaluated v steps _ _ -> case matchBoolCon v of
                        Just BCFalse ->
                            let _divIota :: IotaStepsTo (compileIotaHalt sig expr) IIota -> Void
                                _divIota st = typedToIotaHaltFalseDiverges sig ws expr v (Succ Zero) IIota ht pe steps Refl eqCnt st iotaNFIota
                                haltIffOk = case typedToIotaHaltIff sig ws expr v (Succ Zero) Zero ht pe steps Refl eqCnt (LESucc LEZero) of
                                    Iff _ _bwd -> True
                                totalIffOk = case typedToIotaTotalIff sig ws expr v (Succ Zero) Zero ht pe steps Refl eqCnt (LESucc LEZero) of
                                    (Iff _ _bwdT, Iff fwdF bwdF) ->
                                        case bwdF (fwdF Refl) of Refl -> iotaLen (fwdF Refl) /= Zero
                                closedOk =
                                    closedPureLeaves (compileIotaHaltClosedPure sig expr) /= Zero
                                        && closedPureLeaves (compileIotaTotalClosedPure sig expr) /= Zero
                             in haltIffOk && totalIffOk && closedOk
                        _ -> False
                    OutOfFuel _ _ _ -> False
                Nothing -> False
            Nothing -> False
     in omegaOk
            && checkTrue
                [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
                (EApp notE falseE)
                Refl
            && checkFalse
                [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
                (EApp notE trueE)
                Refl

-- | Verify 'decidePureRTerm' accepts erased slots and rejects primitives and literal cases.
testDecidePureRTerm :: Bool
testDecidePureRTerm =
    let okPure = case decidePureRTerm (eraseTerm (EApp notE trueE)) of
            Just _ -> True
            Nothing -> False
        okErasedSlots = case decidePureRTerm (RCon Zero Zero [TagTy, TagTyK, TagTyArr, TagCo, TagTm, TagTm] [RVar Zero, RVar Zero]) of
            Just _ -> True
            Nothing -> False
        rejLit = case decidePureRTerm (RLit (LInt (Nonnegative BZero))) of
            Nothing -> True
            Just _ -> False
        rejCaseLit = case decidePureRTerm (RCaseLit (RVar Zero) [] [] (RVar Zero)) of
            Nothing -> True
            Just _ -> False
        rejPrimSlot = case decidePureRTerm (RCon Zero Zero [TagPrim] [RVar Zero]) of
            Nothing -> True
            Just _ -> False
     in okPure && okErasedSlots && rejLit && rejCaseLit && rejPrimSlot

-- | Verify the 'CheckedDefs Complete' (.ohs) bridge across both 'DefTransparent' and 'DefChecked' entries.
testCheckedDefsVerifiedBridge :: Bool
testCheckedDefsVerifiedBridge =
    let runOn ::
            foreach (sig :: Sig) ->
            conCount sig (Succ Zero) :~: Succ (Succ Zero) ->
            Bool
        runOn sig eqCnt = case wfSig sig of
            Nothing -> False
            Just ws ->
                let cr = checkedRolesOf sig ws
                    notTy = TArr ModeP unmatchTy TMultMany boolTy boolTy
                    bodyTrue = EApp (EVar (Succ Zero)) falseE
                    bodyFalse = EApp (EVar (Succ (Succ Zero))) (EVar Zero)
                 in case (I.elaborateTy Zero Zero notTy, I.elaborateE Zero Zero notE) of
                        (Just (I.ImageTy (Is tNot) Refl), Just (I.ImageE (Is eNot) Refl)) ->
                            case extendTransparentIn sig cr IC.Empty EmptyCtx tNot eNot of
                                Nothing -> False
                                Just (TransparentExt (Is g1) Refl wg1 rt1 de1) ->
                                    let defs1 = DefTransparent (Is (I.forgetTy tNot)) (Is (I.forgetE eNot)) rt1 de1 DefsEmpty
                                     in case (I.elaborateTy (Succ (Succ Zero)) (Succ (Succ Zero)) boolTy, I.elaborateE (Succ (Succ Zero)) (Succ (Succ Zero)) bodyTrue) of
                                            (Just (I.ImageTy (Is tTrue) Refl), Just (I.ImageE (Is eTrue) Refl)) ->
                                                case extendCheckedIn sig cr g1 wg1 tTrue eTrue of
                                                    Nothing -> False
                                                    Just (CheckedExt wg2 rt2 de2) ->
                                                        let defs2 = DefChecked (Is (I.forgetTy tTrue)) (Is (I.forgetE eTrue)) rt2 de2 defs1
                                                            okTrue = case compileCheckedMhs sig (IC.forgetContext g1) defs1 (I.forgetE eTrue) (I.forgetTy tTrue) de2 of
                                                                MkVerifiedMhs (Is cE) _ cHt cBasis ->
                                                                    case decidePureRTerm (eraseTerm cE) of
                                                                        Nothing -> False
                                                                        Just pe -> case eval sig ws n20 cE cHt of
                                                                            Evaluated v st _ _ -> case matchBoolCon v of
                                                                                Just BCTrue ->
                                                                                    let mhsH = verifiedMhsCon sig ws cE v (Succ Zero) (Succ Zero) (Succ Zero) cHt pe st Refl eqCnt (LESucc (LESucc LEZero))
                                                                                        iotaH = verifiedIotaCon sig ws cE v (Succ Zero) (Succ Zero) (Succ Zero) cHt pe st Refl eqCnt (LESucc (LESucc LEZero))
                                                                                        mhsIffOk = case verifiedMhsBoolIff @_ @(Succ Zero) sig ws cE v (Succ Zero) (Succ Zero) cHt pe st Refl eqCnt (LESucc (LESucc LEZero)) of
                                                                                            Iff f b -> case b (f Refl) of Refl -> True
                                                                                        haltIffOk = case verifiedIotaHaltIff sig ws cE v (Succ Zero) (Succ Zero) cHt pe st Refl eqCnt (LESucc (LESucc LEZero)) of
                                                                                            Iff f b -> case b (f Refl) of Refl -> iotaLen (f Refl) /= Zero
                                                                                        totIffOk = case verifiedIotaTotalIff sig ws cE v (Succ Zero) (Succ Zero) cHt pe st Refl eqCnt (LESucc (LESucc LEZero)) of
                                                                                            (Iff f b, _) -> case b (f Refl) of Refl -> iotaLen (f Refl) /= Zero
                                                                                        iotaArtOk = case compileCheckedIota sig (IC.forgetContext g1) defs1 (I.forgetE eTrue) (I.forgetTy tTrue) de2 of
                                                                                            MkVerifiedIota _ _ _ cp -> closedPureLeaves cp /= Zero
                                                                                        haltArtOk = case compileCheckedIotaHalt sig (IC.forgetContext g1) defs1 (I.forgetE eTrue) (I.forgetTy tTrue) de2 of
                                                                                            MkVerifiedIotaHalt _ _ _ cp -> closedPureLeaves cp /= Zero
                                                                                        totArtOk = case compileCheckedIotaTotal sig (IC.forgetContext g1) defs1 (I.forgetE eTrue) (I.forgetTy tTrue) de2 of
                                                                                            MkVerifiedIotaTotal _ _ _ cp -> closedPureLeaves cp /= Zero
                                                                                     in inBasisSize cBasis /= Zero
                                                                                            && combHeadLen mhsH /= Zero
                                                                                            && iotaHeadLen iotaH /= Zero
                                                                                            && mhsIffOk
                                                                                            && haltIffOk
                                                                                            && totIffOk
                                                                                            && iotaArtOk
                                                                                            && haltArtOk
                                                                                            && totArtOk
                                                                                _ -> False
                                                                            OutOfFuel _ _ _ -> False
                                                            okFalse = case (I.elaborateTy (Succ (Succ (Succ Zero))) (Succ (Succ (Succ Zero))) boolTy, I.elaborateE (Succ (Succ (Succ Zero))) (Succ (Succ (Succ Zero))) bodyFalse) of
                                                                (Just (I.ImageTy (Is tF) Refl), Just (I.ImageE (Is eF) Refl)) ->
                                                                    case extendCheckedIn sig cr (IC.Extend (IC.TermVar tTrue) g1) wg2 tF eF of
                                                                        Nothing -> False
                                                                        Just (CheckedExt _ _ de3) ->
                                                                            case compileCheckedIotaHalt sig (IC.forgetContext (IC.Extend (IC.TermVar tTrue) g1)) defs2 (I.forgetE eF) (I.forgetTy tF) de3 of
                                                                                MkVerifiedIotaHalt (Is cE) _ cHt cCp ->
                                                                                    case decidePureRTerm (eraseTerm cE) of
                                                                                        Nothing -> False
                                                                                        Just pe -> case eval sig ws n20 cE cHt of
                                                                                            Evaluated v st _ _ -> case matchBoolCon v of
                                                                                                Just BCFalse ->
                                                                                                    let _noHalt :: IotaStepsTo (compileIotaHalt sig cE) IIota -> Void
                                                                                                        _noHalt s = verifiedIotaHaltFalseDiverges sig ws cE v (Succ Zero) IIota cHt pe st Refl eqCnt s iotaNFIota
                                                                                                        totOk = case verifiedIotaTotalIff sig ws cE v (Succ Zero) Zero cHt pe st Refl eqCnt (LESucc LEZero) of
                                                                                                            (_, Iff f b) -> case b (f Refl) of Refl -> iotaLen (f Refl) /= Zero
                                                                                                     in closedPureLeaves cCp /= Zero && totOk
                                                                                                _ -> False
                                                                                            OutOfFuel _ _ _ -> False
                                                                _ -> False
                                                         in okTrue && okFalse
                                            _ -> False
                        _ -> False
     in runOn
            [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]]
            Refl

-- | Runtime test list for Milestones 5b and 5c verified combinator compilation.
combTests :: List (Tuple2 String Bool)
combTests =
    [ ("MicroHs Scott constructor combinators match I, K, A, U, P, J, O, K2, K3, K4", testMicroHsScottCombinators)
    , ("CakeML 18-pass elimination preserves basis invariants and reflects 14 passes", testCakeMLElimAndReflection)
    , ("Barker Iota 5/9/11-step head derivations and Takahashi confluence", testBarkerIotaDerivationsAndConfluence)
    , ("typed Core not True / not False compile end-to-end to MicroHs and Barker Iota", testTypedNotBoolToMhsAndIota)
    , ("call-by-need shared thunk compiles end-to-end to MicroHs and Barker Iota", testNeedSharedThunkToMhsAndIota)
    , ("Peano Nat readback (add2 1 -> 3, EFix 1 -> 1, recursive plus 1 2 -> 3) in Barker Iota", testPeanoNatIotaReadback)
    , ("single-iota halt/total wrappers and constructive Omega divergence on not True / not False", testSingleIotaHaltAndTotalWrappers)
    , ("decidePureRTerm accepts erased slots and rejects primitives and literal cases", testDecidePureRTerm)
    , ("CheckedDefs Complete bridge (DefTransparent + DefChecked) to MicroHs and single-iota Iota", testCheckedDefsVerifiedBridge)
    ]
