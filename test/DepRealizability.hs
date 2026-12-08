{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and compile-time tests for Slice 13c (realizability over the
kernel's combinators):

  * 13c-1: the term model 'combTermIsCombinatoryAlgebra'
    ("DHCore.Dep.Comb.Algebra"). The generic lemma 'skkIdentity' derives
    @S K K x ~ x@ from the record fields alone. The test applies it to the
    term model and reads the conversion back as a reduction to a probe.
  * 13c-2: realizers of System T types ("DHCore.Dep.Comb.Realizability").
  * 13c-2b: the compiled lambda program realizes the type of the term.
  * 13c-3: closed Layer-1 derivations that the System T compiler accepts
    have realizers ('logicalRealizes').
-}
module DepRealizability (
    realizabilityTests,
    skkIdentity,
    kZeroRealizesNat,
) where

import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Comb.Algebra (IsCombinatoryAlgebra (..), combTermIsCombinatoryAlgebra)
import DHCore.Dep.Comb.Confluence (CombConv (..), CombStep (..), CombStepsTo, combConvToProbe)
import DHCore.Dep.Comb.Realizability (
    CompiledRealizer (..),
    NatReal (..),
    Realizes,
    compiledLamRealizes,
    compiledRealizes,
    logicalRealizes,
    numeralC (..),
    realizeSysT,
    realizedNumeral,
    realizesConv,
    recMhs (..),
    skSysT,
    tToComb (..),
 )
import DHCore.Dep.Comb.Syntax (CombOp (..), CombTerm (..), compileOpt (..), lowerToSK (..))
import DHCore.Dep.Hilbert.BetaSyntax (TTerm (..), TTy (..), eraseTTermToLam (..), natToTTerm (..))
import DHCore.Dep.Hilbert.SystemT (HaltsNat (..), HasSysT (..), natToTTermTyped, tAddTyped)
import DHCore.Dep.Hilbert.SystemTCompile (
    RecognizedLogicalSysT (..),
    compileSystemTExt,
    recognizeClosedSystemT,
    recognizeClosedSystemTExt,
 )
import DHCore.Dep.Hilbert.SystemTCompileCore (sysTNormalizes)
import DHCore.Dep.Hilbert.SystemTCompileSyntax (descToTTy (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Expr (..), MatchFlag (..), SlotTag (..), TermMode (..), Ty (TCon, TMultMany, TTm))
import qualified DHCore.Dep.Syntax as S
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality.Dependent (Matchability)
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Derive the identity law @S K K x ~ x@ from the fields of any combinatory algebra.
skkIdentity ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) ->
    eqv (app (app (app s k) k) x) x
skkIdentity k ca x = caTrans ca (caS ca k k x) (caK ca @(app k x) x)

-- | @K K p0@ realizes 'TNat' over Scott numerals (@K@, @J@): it converts to the numeral @K@.
kZeroRealizesNat :: Realizes (CComb CK) (CComb CJ) TNat (CApp (CApp (CComb CK) (CComb CK)) (CProbe Zero))
kZeroRealizesNat =
    realizesConv
        @(CComb CK)
        @(CComb CJ)
        TNat
        (CApp (CApp (CComb CK) (CComb CK)) (CProbe Zero))
        (CCFwd (CComb CK) CStepK CCRefl)
        (MkNatReal Zero CCRefl)

-- | Number of steps in a combinator reduction path.
stepsLen :: CombStepsTo a b -> Nat
stepsLen StarRefl = Zero
stepsLen (StarStep _ rest) = Succ (stepsLen rest)

-- | In the term model, @S K K p0@ reduces to the probe @p0@ in two steps (S, then K).
testSkkTermModel :: Bool
testSkkTermModel =
    stepsLen (combConvToProbe (skkIdentity (CComb CK) combTermIsCombinatoryAlgebra (CProbe Zero)))
        == Succ (Succ Zero)

--------------------------------------------------------------------------------
-- Slice 13c-2: realizers of System T types in pure {S, K}
--------------------------------------------------------------------------------

natToInt :: Nat -> Int
natToInt Zero = 0
natToInt (Succ n) = 1 + natToInt n

{- | Apply a realizer over the @{S, K}@ numerals to numeral arguments, and
read back the numeral that it realizes. Only first-order types
@Nat -> ... -> Nat@ are read back.
-}
applyRealizer ::
    foreach (ty :: TTy) (c :: CombTerm) ->
    Realizes (CComb CK) (lowerToSK (CComb CJ)) ty c ->
    List Nat ->
    Maybe Int
applyRealizer TNat _ (MkNatReal n _) [] = Just (natToInt n)
applyRealizer TNat _ _ (_ : _) = Nothing
applyRealizer (TArr TNat b) c real (m : ms) =
    applyRealizer
        b
        (CApp c (numeralC (CComb CK) (lowerToSK (CComb CJ)) m))
        (real (numeralC (CComb CK) (lowerToSK (CComb CJ)) m) (MkNatReal m CCRefl))
        ms
applyRealizer (TArr TNat _) _ _ [] = Nothing
applyRealizer (TArr (TArr _ _) _) _ _ _ = Nothing

-- | The @{S, K}@ realizer of System T addition @C TRec (K TSucc)@ adds 2 and 3.
testSkAddRealizer :: Bool
testSkAddRealizer =
    applyRealizer
        (TArr TNat (TArr TNat TNat))
        ( tToComb
            (CComb CK)
            (CComb CS)
            (CComb CK)
            (lowerToSK (CComb CJ))
            (lowerToSK recMhs)
            ( TApp
                ( TApp
                    (TApp (TApp TS (TApp (TApp (TApp (TApp TS (TApp TK TS)) TK) (TApp (TApp TS (TApp TK TS)) TK)) TS)) (TApp TK TK))
                    TRec
                )
                (TApp TK TSucc)
            )
        )
        ( realizeSysT
            (CComb CK)
            (CComb CS)
            (CComb CK)
            (lowerToSK (CComb CJ))
            (lowerToSK recMhs)
            skSysT
            ( TApp
                ( TApp
                    (TApp (TApp TS (TApp (TApp (TApp (TApp TS (TApp TK TS)) TK) (TApp (TApp TS (TApp TK TS)) TK)) TS)) (TApp TK TK))
                    TRec
                )
                (TApp TK TSucc)
            )
            (TArr TNat (TArr TNat TNat))
            tAddTyped
        )
        [Succ (Succ Zero), Succ (Succ (Succ Zero))]
        == Just 5

-- | The number of steps of a conversion.
convLen :: CombConv a b -> Int
convLen CCRefl = 0
convLen (CCFwd _ _ rest) = 1 + convLen rest
convLen (CCBwd _ _ rest) = 1 + convLen rest

{- | Evaluate a closed System T term of type 'TNat' and convert its @{S, K}@
image to the numeral of its value ('realizedNumeral').
-}
realizedValue :: foreach (t :: TTerm) -> HasSysT t TNat -> Maybe Int
realizedValue t ht = case sysTNormalizes t ht of
    MkHaltsNat (Is n) num ->
        if convLen (realizedNumeral (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) skSysT t num) > 0
            then Just (natToInt n)
            else Nothing

-- | The @{S, K}@ image of the System T term @add 2 3@ converts to the numeral 5.
testRealizedNumeralAdd :: Bool
testRealizedNumeralAdd =
    realizedValue
        ( TApp
            ( TApp
                ( TApp
                    ( TApp
                        (TApp (TApp TS (TApp (TApp (TApp (TApp TS (TApp TK TS)) TK) (TApp (TApp TS (TApp TK TS)) TK)) TS)) (TApp TK TK))
                        TRec
                    )
                    (TApp TK TSucc)
                )
                (natToTTerm (Succ (Succ Zero)))
            )
            (natToTTerm (Succ (Succ (Succ Zero))))
        )
        ( HTApp
            (Is TNat)
            (HTApp (Is TNat) tAddTyped (natToTTermTyped (Succ (Succ Zero))))
            (natToTTermTyped (Succ (Succ (Succ Zero))))
        )
        == Just 5

-- | Signature with one declaration: @data Nat = Z | S Nat@.
natSigR :: Sig
natSigR = [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]]

natTyR :: Ty
natTyR = TCon Zero

arrR :: Ty -> Ty -> Ty
arrR = S.TArr ModeP (TTm (EMatch Unmatchable)) TMultMany

zR :: Expr
zR = ECon Zero Zero [] [] [] [] []

sR :: Expr -> Expr
sR x = ECon Zero (Succ Zero) [] [TagTm] [] [] [x]

natR :: Int -> Expr
natR k
    | k <= 0 = zR
    | otherwise = sR (natR (k - 1))

-- | Curried @plus :: Nat -> Nat -> Nat@ by primitive recursion on the first argument.
plusR :: Expr
plusR =
    EFix
        (arrR natTyR (arrR natTyR natTyR))
        ( ELam
            ModeP
            TMultMany
            natTyR
            ( ECase
                TMultMany
                (EVar Zero)
                (arrR natTyR natTyR)
                [ ELam ModeP TMultMany natTyR (EVar Zero)
                , ELam
                    ModeP
                    TMultMany
                    natTyR
                    (ELam ModeP TMultMany natTyR (sR (EApp (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar (Succ Zero))) (EVar Zero))))
                ]
            )
        )

{- | Check and compile a closed Core program, take the @{S, K}@ image of the
compiled System T program, and run its realizer on numeral arguments.
-}
realizedCore :: Sig -> Expr -> List Nat -> Maybe Int
realizedCore sig e args = case checkClosed sig e of
    Nothing -> Nothing
    Just (Checked ws ty dh) -> case recognizeClosedSystemTExt sig e ty ws dh of
        Nothing -> Nothing
        Just extFrag -> case compiledRealizes (compileSystemTExt sig e ty dh extFrag) of
            MkCompiledRealizer _ desc tt _ _ _ _ real _ ->
                applyRealizer
                    (descToTTy desc)
                    (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) tt)
                    real
                    args

-- | The compiled closed program @plus 2 3@ has an @{S, K}@ image that realizes the numeral 5.
testCompiledPlusClosed :: Bool
testCompiledPlusClosed = realizedCore natSigR (EApp (EApp plusR (natR 2)) (natR 3)) [] == Just 5

-- | The compiled function @plus@ has an @{S, K}@ image that realizes @Nat -> Nat -> Nat@.
testCompiledPlusFunction :: Bool
testCompiledPlusFunction = realizedCore natSigR plusR [Succ (Succ Zero), Succ (Succ (Succ Zero))] == Just 5

-- | The compiled lambda program of System T addition @C TRec (K TSucc)@ adds 2 and 3.
testCompiledLamAdd :: Bool
testCompiledLamAdd =
    applyRealizer
        (TArr TNat (TArr TNat TNat))
        ( lowerToSK
            ( compileOpt
                ( eraseTTermToLam
                    ( TApp
                        ( TApp
                            (TApp (TApp TS (TApp (TApp (TApp (TApp TS (TApp TK TS)) TK) (TApp (TApp TS (TApp TK TS)) TK)) TS)) (TApp TK TK))
                            TRec
                        )
                        (TApp TK TSucc)
                    )
                )
            )
        )
        ( compiledLamRealizes
            ( TApp
                ( TApp
                    (TApp (TApp TS (TApp (TApp (TApp (TApp TS (TApp TK TS)) TK) (TApp (TApp TS (TApp TK TS)) TK)) TS)) (TApp TK TK))
                    TRec
                )
                (TApp TK TSucc)
            )
            (TArr TNat (TArr TNat TNat))
            tAddTyped
        )
        [Succ (Succ Zero), Succ (Succ (Succ Zero))]
        == Just 5

-- | @pred :: Nat -> Nat@ by an ordinary case.
predR :: Expr
predR =
    ELam
        ModeP
        TMultMany
        natTyR
        (ECase TMultMany (EVar Zero) natTyR [zR, ELam ModeP TMultMany natTyR (EVar Zero)])

{- | Check a closed Core program, recognize it as a Layer-1 logical
derivation, and run the realizer of its compiled lambda program
('logicalRealizes') on numeral arguments.
-}
realizedLogical :: Sig -> Expr -> List Nat -> Maybe Int
realizedLogical sig e args = case checkClosed sig e of
    Nothing -> Nothing
    Just (Checked ws ty dh) -> case recognizeClosedSystemT sig e ty ws dh of
        Nothing -> Nothing
        Just (MkRecognizedLogicalSysT dl frag) -> case logicalRealizes sig e ty dl frag of
            MkCompiledRealizer _ desc tt _ _ _ _ _ lamReal ->
                applyRealizer
                    (descToTTy desc)
                    (lowerToSK (compileOpt (eraseTTermToLam tt)))
                    lamReal
                    args

-- | The Layer-1 successor function: the compiled lambda program maps 2 to 3.
testLogicalSucc :: Bool
testLogicalSucc = realizedLogical natSigR (ELam ModeP TMultMany natTyR (sR (EVar Zero))) [Succ (Succ Zero)] == Just 3

-- | The Layer-1 program @pred 3@: the compiled lambda program realizes 2.
testLogicalPred :: Bool
testLogicalPred = realizedLogical natSigR (EApp predR (natR 3)) [] == Just 2

-- | All Slice 13c realizability tests.
realizabilityTests :: List (Tuple2 String Bool)
realizabilityTests =
    [ ("13c-1 term model: S K K p0 converts to p0 through the generic combinatory-algebra laws", testSkkTermModel)
    , ("13c-2 {S, K} realizer of System T addition maps 2 and 3 to 5", testSkAddRealizer)
    , ("13c-2 compiled Core plus 2 3: the {S, K} image realizes 5", testCompiledPlusClosed)
    , ("13c-2 compiled Core plus: the {S, K} image realizes Nat -> Nat -> Nat (2 + 3 = 5)", testCompiledPlusFunction)
    , ("13c-2 FullTStep link: the {S, K} image of System T add 2 3 converts to the numeral 5", testRealizedNumeralAdd)
    , ("13c-2b compiled lambda program of System T addition maps 2 and 3 to 5", testCompiledLamAdd)
    , ("13c-3 Layer-1 successor: the compiled lambda program maps 2 to 3", testLogicalSucc)
    , ("13c-3 Layer-1 pred 3: the compiled lambda program realizes 2", testLogicalPred)
    ]
