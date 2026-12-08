{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | End-to-end runtime and proof-forcing tests for the typed Gödel System T
fragment recognizer, compiler, runtime adequacy theorem, and verified
combinator lowering ("DHCore.Dep.Hilbert.SystemTCompile").

Tests cover:

  * Certified signature classification ('checkSysTSig') across 'Void', 'Unit',
    'Bool', 'Ordering', Peano 'Nat', indexed wrappers ('Tag'), acyclic
    monomorphic newtypes ('Age', 'TagW'), algebraic wrappers over newtypes
    ('AgeBox'), erased-slot GADTs ('EqNat'), plus Soundness Guard #1 rejection
    of self-recursive (@data Loop = MkLoop Loop@) and mutually cyclic wrappers.
  * Layer 1 ('recognizeClosedSystemT' / 'compileSystemT'): all 8 non-recursive
    @DepTag@ functions (@tag@, @tagSucc@, @keep@, @twice@, @retag@, @tagTwo@,
    @twiceOne@, @isZero@), 'Void' vacuous match, 'Unit', 3-way 'Ordering'
    switch, 'Matchability', acyclic newtype casts ('Age', 'TagW'), wrapper over
    newtype ('AgeBox'), 'ELet', higher-order functions, retained 'ECaseR',
    erased index quantifiers ('ETLam'/'ETApp'), and 'embedLayer1ToExt'.
  * Layer 2 ('recognizeClosedSystemTExt' / 'compileSystemTExt'): @double@,
    curried @DepPlus.plus@, nested primitive-recursive @mul@, and retained
    @ECaseR@ primitive recursion (@DepTag.deep@), verifying exact 'evalSysT',
    fuel-free 'sysTNormalizes' / 'HaltsNat', full strong normalization ('SNT'
    / 'SNTOpen' / 'compileSystemTSN' / 'compileSystemTExtSN' under 'FullTStep'
    including non-WHNF interior redexes and 'whnfStepsToFullSteps' paths),
    erased 'RAdeq' ('RIsNumeral' / 'EnumAdeq' / 'WrapVal'), and full verified
    lowering to Scott lambda, MicroHs, @{S, K}@, and Barker Iota.
  * Fail-closed negative controls (both Layer 1 and Layer 2 return 'Nothing'):
    @Omega@ via negative newtype and negative datatype (no @Y_Tromp@),
    'efixInhabitsVoid', non-'Nat' 'EFix', Soundness Guard #1 cyclic wrappers,
    all 5 Soundness Guard #2 violations (@f@ in base branch, unapplied @f@,
    @f (S m)@, @f n@, and 2-step @half@), Level-1 'ETLam KType' polymorphism,
    multi-field @Pair@, recursive @List@, and primitive literals.
-}
module DepSystemTCompile (systemTCompileTests) where

import DHCore.Dep.Check (Checked (..), checkClosed, wfSig)
import DHCore.Dep.Comb.Confluence (CombHeadStepsTo)
import DHCore.Dep.Comb.Iota (IotaHeadStepsTo)
import DHCore.Dep.EraseThm.Runtime (RTerm)
import DHCore.Dep.EraseThm.Step (RStepsTo, eraseTerm (..))
import DHCore.Dep.Hilbert.BetaSyntax (TTerm)
import qualified DHCore.Dep.Hilbert.BetaSyntax as BS
import DHCore.Dep.Hilbert.SystemT (
    HaltsNat (..),
    HasSysT (..),
    IsNumeral (..),
    SystemTProbeResult (..),
    TWhnfStepsTo (..),
    evalSysT,
 )
import DHCore.Dep.Hilbert.SystemTCompile (
    Both (..),
    CompiledIotaResult (..),
    CompiledMhsResult (..),
    CompiledNatResult (..),
    CompiledSKResult (..),
    CompiledSN (..),
    CompiledSysT (..),
    EnumAdeq (..),
    FullTOpenStep (..),
    FullTStep (..),
    HasTOpen (..),
    MatchAdeq (..),
    NatAdeq (..),
    RAdeq,
    RIsNumeral (..),
    RecognizedLogicalSysT (..),
    RecognizedSysTSig (..),
    SNT,
    SNTOpen,
    SysTDeclDesc (..),
    SysTTyDesc (..),
    SystemTProbeResultWrapper (..),
    TOpen (..),
    WrapVal (..),
    checkSysTSig,
    compileSystemT,
    compileSystemTExt,
    compileSystemTExtSN,
    compileSystemTExtToIota,
    compileSystemTSN,
    compileSystemTToIota,
    compileSystemTToLam,
    compileSystemTToMhs,
    compileSystemTToSK,
    compiledHaltsNat,
    compiledStronglyNormalizes,
    embedLayer1ToExt,
    lookupDeclDesc,
    openSysTStronglyNormalizes,
    recognizeClosedSystemT,
    recognizeClosedSystemTExt,
    recognizeLogicalSystemT,
    snAppR,
    snStep,
    snSteps,
    sysTStronglyNormalizes,
    unwrapR (..),
    whnfStepsToFullSteps,
 )
import DHCore.Dep.Logical (
    checkLogicalSig,
    efixInhabitsVoid,
    efixVoidExpr,
    mkLogicalWfSig,
    negDataInhabitsVoid,
    negDataSig,
    negDataVoidExpr,
    negNewtypeInhabitsVoid,
    negNewtypeSig,
    negNewtypeVoidExpr,
    voidSig,
    wfNegDataSig,
    wfNegNewtypeSig,
    wfVoidSig,
 )
import DHCore.Dep.Prim (Binary (..), PrimLit (..), Signed (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Is (..), Lookup (..), Sig, Slot (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    tConApp,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Flip (..), Star (..))
import Data.Relation.WellFounded.Dependent (Acc (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

n0, n1, n2, n3, n4, n5, n6, n7, n8, n9 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3
n5 = Succ n4
n6 = Succ n5
n7 = Succ n6
n8 = Succ n7
n9 = Succ n8

unmatchTy :: Ty
unmatchTy = TTm (EMatch Unmatchable)

arr :: Ty -> Ty -> Ty
arr = TArr ModeP unmatchTy TMultMany

natToInt :: Nat -> Int
natToInt Zero = 0
natToInt (Succ n) = 1 + natToInt n

--------------------------------------------------------------------------------
-- Proof-forcing helpers (ensure every theorem witness is genuinely evaluated)
--------------------------------------------------------------------------------

whnfLen :: TWhnfStepsTo a b -> Int
whnfLen TWStepsRefl = 0
whnfLen (TWStepsCons _ rest) = 1 + whnfLen rest

numLen :: IsNumeral u n -> Int
numLen (NumZero st) = whnfLen st
numLen (NumSucc st rest) = 1 + whnfLen st + numLen rest

rStepsLen :: RStepsTo a b -> Int
rStepsLen StarRefl = 0
rStepsLen (StarStep _ rest) = 1 + rStepsLen rest

rNumLen :: RIsNumeral d r n -> Int
rNumLen (RNumZero st) = rStepsLen st
rNumLen (RNumSucc _ st rest) = 1 + rStepsLen st + rNumLen rest

combStepsLen :: CombHeadStepsTo a b -> Int
combStepsLen StarRefl = 0
combStepsLen (StarStep _ rest) = 1 + combStepsLen rest

iotaStepsLen :: IotaHeadStepsTo a b -> Int
iotaStepsLen StarRefl = 0
iotaStepsLen (StarStep _ rest) = 1 + iotaStepsLen rest

forceSNOpenStep :: SNTOpen a -> FullTOpenStep a b -> SNTOpen b
forceSNOpenStep (Acc prev) st = prev (MkFlip st)

forceNumeralSN :: SNT u -> IsNumeral u n -> Bool
forceNumeralSN sn (NumZero st) = case snSteps sn (whnfStepsToFullSteps st) of
    Acc _ -> True
forceNumeralSN sn (NumSucc st rest) =
    let snSuccTerm = snSteps sn (whnfStepsToFullSteps st)
     in forceNumeralSN (snAppR snSuccTerm) rest

checkCompiledLayer1SN :: Sig -> Expr -> Bool
checkCompiledLayer1SN sig e = case checkClosed sig e of
    Nothing -> False
    Just (Checked ws ty dh) -> case recognizeClosedSystemT sig e ty ws dh of
        Nothing -> False
        Just (MkRecognizedLogicalSysT dl frag) ->
            case compileSystemTSN sig e ty dl frag of
                MkCompiledSN _ _ _ _ _ _ (Acc _) -> True

checkCompiledLayer1NatSN :: Sig -> Expr -> Int -> Bool
checkCompiledLayer1NatSN sig e wantN = case checkClosed sig e of
    Nothing -> False
    Just (Checked ws ty dh) -> case recognizeClosedSystemT sig e ty ws dh of
        Nothing -> False
        Just (MkRecognizedLogicalSysT dl frag) ->
            let cs = compileSystemT sig e ty dl frag
                snOk = case (compileSystemTSN sig e ty dl frag, compiledStronglyNormalizes cs) of
                    (MkCompiledSN _ _ _ _ _ _ (Acc _), MkCompiledSN _ _ _ _ _ _ (Acc _)) -> True
             in snOk && case compiledHaltsNat cs of
                    Just (MkCompiledNatResult _ tt Refl hNat (MkHaltsNat (Is nHalt) numHalt) _) ->
                        natToInt nHalt == wantN && forceNumeralSN (sysTStronglyNormalizes tt BS.TNat hNat) numHalt
                    Nothing -> False

checkCompiledLayer2SN :: Sig -> Expr -> Bool
checkCompiledLayer2SN sig e = case checkClosed sig e of
    Nothing -> False
    Just (Checked ws ty dh) -> case recognizeClosedSystemTExt sig e ty ws dh of
        Nothing -> False
        Just extFrag ->
            case compileSystemTExtSN sig e ty dh extFrag of
                MkCompiledSN _ _ _ _ _ _ (Acc _) -> True

checkCompiledLayer2NatSN :: Sig -> Expr -> Int -> Bool
checkCompiledLayer2NatSN sig e wantN = case checkClosed sig e of
    Nothing -> False
    Just (Checked ws ty dh) -> case recognizeClosedSystemTExt sig e ty ws dh of
        Nothing -> False
        Just extFrag ->
            let cs = compileSystemTExt sig e ty dh extFrag
                snOk = case compileSystemTExtSN sig e ty dh extFrag of
                    MkCompiledSN _ _ _ _ _ _ (Acc _) -> True
             in snOk && case compiledHaltsNat cs of
                    Just (MkCompiledNatResult _ tt Refl hNat (MkHaltsNat (Is nHalt) numHalt) _) ->
                        natToInt nHalt == wantN && forceNumeralSN (sysTStronglyNormalizes tt BS.TNat hNat) numHalt
                    Nothing -> False

forceAdeqInner :: foreach (inner :: SysTTyDesc) (u :: TTerm) (r :: RTerm) -> Int -> RAdeq inner u r -> Bool
forceAdeqInner (TDNat _) _ _ wantN (MkNatAdeq (Is nAd) numAd rNumAd) =
    natToInt nAd == wantN && numLen numAd >= 0 && rNumLen rNumAd >= 0
forceAdeqInner (TDEnum _ _ _) _ _ wantN (MkEnumAdeq (Is iAd) _ _ _ _ numAd stR) =
    natToInt iAd == wantN && numLen numAd >= 0 && rStepsLen stR >= 0
forceAdeqInner TDMatch _ _ wantN (MkMatchAdeq (Is mf) numAd stR) =
    let mfTag = case mf of
            Matchable -> 0
            Unmatchable -> 1
     in mfTag == wantN && numLen numAd >= 0 && rStepsLen stR >= 0
forceAdeqInner (TDWrap _ ord inner) u r wantN (MkBoth (MkWrapVal _ _ stCon) adInner) =
    rStepsLen stCon >= 0 && forceAdeqInner inner u (unwrapR ord r) wantN adInner
forceAdeqInner _ _ _ _ _ = False

forceAdeqCore :: foreach (e :: Expr) -> SysTTyDesc -> CompiledSysT sig e ty -> Int -> Bool
forceAdeqCore e wantDesc cs@(MkCompiledSysT _ desc tt _ hSys ad) wantN =
    case compiledHaltsNat cs of
        Nothing -> False
        Just (MkCompiledNatResult _ _ Refl hNat (MkHaltsNat (Is nHalt) numHalt) _) ->
            let semOk = natToInt (evalSysT hNat) == wantN
                haltOk = natToInt nHalt == wantN && numLen numHalt >= 0
                descOk = desc == wantDesc
                adeqOk = forceAdeqInner desc tt (eraseTerm e) wantN ad
                lamOk = case compileSystemTToLam cs of
                    Just (MkSystemTProbeWrapper _ _ _ _ (MkSystemTProbe (Is nL) numL _)) ->
                        natToInt nL == wantN && numLen numL >= 0
                    Nothing -> False
             in descOk && semOk && haltOk && adeqOk && lamOk && (hSys `seq` True)

forceAdeqNat :: foreach (e :: Expr) -> SysTTyDesc -> CompiledSysT sig e ty -> Int -> Bool
forceAdeqNat e wantDesc cs wantN =
    let mhsOk = case compileSystemTToMhs cs of
            Just (MkCompiledMhsResult _ _ nM _ numM _ stM) ->
                natToInt nM == wantN && numLen numM >= 0 && combStepsLen stM >= 0
            Nothing -> False
        skOk = case compileSystemTToSK cs of
            Just (MkCompiledSKResult _ _ nS _ numS _ stS) ->
                natToInt nS == wantN && numLen numS >= 0 && combStepsLen stS >= 0
            Nothing -> False
     in forceAdeqCore e wantDesc cs wantN && mhsOk && skOk

--------------------------------------------------------------------------------
-- Rich System T signature and constructors
--------------------------------------------------------------------------------

{- | Rich System T signature combining all supported constructs:
  * 0: @Void@
  * 1: @Unit@
  * 2: @Bool@
  * 3: @Ordering@ (@LT | EQ | GT@)
  * 4: @Nat@ (@Z | S Nat@)
  * 5: @Tag (n :: Nat) = MkTag Bool@ (indexed algebraic wrapper)
  * 6: @newtype Age = MkAge Nat@ (acyclic monomorphic newtype)
  * 7: @newtype TagW (n :: Nat) = MkTagW (Tag n)@ (index-parameterized newtype)
  * 8: @data AgeBox = MkAgeBox Age@ (algebraic wrapper over newtype)
  * 9: @data EqNat (a :: Nat) (b :: Nat) = ReflNat (a ~ b)@ (erased-slot enum)
-}
sigRich :: Sig
sigRich =
    [ MkDecl [] []
    , MkDecl [] [MkCon []]
    , MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n4)]]
    , MkDecl [KTy (TCon n4)] [MkCon [SField TMultMany (TCon n2)]]
    , MkNewDecl [] (TCon n4)
    , MkNewDecl [KTy (TCon n4)] (TApp (TCon n5) (TVar n0))
    , MkDecl [] [MkCon [SField TMultMany (TCon n6)]]
    , MkDecl [KTy (TCon n4), KTy (TCon n4)] [MkCon [SEq (MkEqn (TVar n1) (TVar n0))]]
    ]

voidTy, unitTy, boolTy, ordTy, natTy, ageTy, ageBoxTy :: Ty
voidTy = TCon n0
unitTy = TCon n1
boolTy = TCon n2
ordTy = TCon n3
natTy = TCon n4
ageTy = TCon n6
ageBoxTy = TCon n8

tagTy :: Ty -> Ty
tagTy n = tConApp n5 [n]

tagWTy :: Ty -> Ty
tagWTy n = tConApp n7 [n]

eqNatTy :: Ty -> Ty -> Ty
eqNatTy a b = tConApp n9 [a, b]

unitE, trueE, falseE, ltE, eqE, gtE, zE :: Expr
unitE = ECon n1 n0 [] [] [] [] []
trueE = ECon n2 n0 [] [] [] [] []
falseE = ECon n2 n1 [] [] [] [] []
ltE = ECon n3 n0 [] [] [] [] []
eqE = ECon n3 n1 [] [] [] [] []
gtE = ECon n3 n2 [] [] [] [] []
zE = ECon n4 n0 [] [] [] [] []

sE :: Expr -> Expr
sE x = ECon n4 n1 [] [TagTm] [] [] [x]

natE :: Int -> Expr
natE k
    | k <= 0 = zE
    | otherwise = sE (natE (k - 1))

mkTagE :: Ty -> Expr -> Expr
mkTagE idx b = ECon n5 n0 [idx] [TagTm] [] [] [b]

mkAgeE :: Expr -> Expr
mkAgeE n = ECastR n (RCoSym (RCoNew n6 []))

unAgeE :: Expr -> Expr
unAgeE a = ECastR a (RCoNew n6 [])

mkTagWE :: Ty -> Expr -> Expr
mkTagWE idx t = ECastR t (RCoSym (RCoNew n7 [idx]))

unTagWE :: Ty -> Expr -> Expr
unTagWE idx tw = ECastR tw (RCoNew n7 [idx])

mkAgeBoxE :: Expr -> Expr
mkAgeBoxE a = ECon n8 n0 [] [TagTm] [] [] [a]

reflNatE :: Ty -> Expr
reflNatE idx = ECon n9 n0 [idx, idx] [TagCo] [] [RANom (CoRefl idx)] []

--------------------------------------------------------------------------------
-- DepTag-style Layer-1 programs (all 8 non-recursive functions)
--------------------------------------------------------------------------------

-- | @isZero :: Nat -> Bool@
isZeroE :: Expr
isZeroE = ELam ModeP TMultMany natTy (ECase TMultMany (EVar n0) boolTy [trueE, ELam ModeP TMultMany natTy falseE])

-- | @tag :: foreach (n :: Nat) -> Tag n@
tagE :: Expr
tagE = ELamR ModeP Required TMultMany natTy (mkTagE (TVar n0) (EApp isZeroE (EVar n0)))

-- | @tagSucc :: foreach (n :: Nat) -> Tag n -> Tag (S n)@
tagSuccE :: Expr
tagSuccE =
    ELamR
        ModeP
        Required
        TMultMany
        natTy
        (ELam ModeP TMultMany (tagTy (TVar n0)) (mkTagE (TPro n4 n1 [] [TVar n1]) falseE))

-- | @keep :: foreach (n :: Nat) -> Tag n -> Tag n@
keepE :: Expr
keepE = ELamR ModeP Required TMultMany natTy (ELam ModeP TMultMany (tagTy (TVar n0)) (EVar n0))

-- | @twice :: foreach (n :: Nat) -> Tag n@
twiceE :: Expr
twiceE = ELamR ModeP Required TMultMany natTy (EApp (EApp keepE (EVar n0)) (EApp tagE (EVar n0)))

-- | @retag :: foreach (n :: Nat) -> Tag n -> Tag n@ (unwraps and re-wraps @Tag@)
retagE :: Expr
retagE =
    ELamR
        ModeP
        Required
        TMultMany
        natTy
        ( ELam
            ModeP
            TMultMany
            (tagTy (TVar n0))
            (ECase TMultMany (EVar n0) (tagTy (TVar n1)) [ELam ModeP TMultMany boolTy (mkTagE (TVar n2) (EVar n0))])
        )

-- | @tagTwo :: Tag (S (S Z))@
tagTwoE :: Expr
tagTwoE = EApp tagE (natE 2)

-- | @twiceOne :: Tag (S Z)@
twiceOneE :: Expr
twiceOneE = EApp twiceE (natE 1)

-- | @notBool :: Bool -> Bool@
notBoolE :: Expr
notBoolE = ELam ModeP TMultMany boolTy (ECase TMultMany (EVar n0) boolTy [falseE, trueE])

-- | @notR :: foreach (b :: Bool) -> Bool@ using 'ECaseR'.
notRE :: Expr
notRE =
    ELamR
        ModeP
        Required
        TMultMany
        boolTy
        ( ECaseR
            TMultMany
            (TVar n0)
            (EVar n0)
            (CoRefl (TVar n0))
            boolTy
            [ ECoLam (TVar n0) (TPro n2 n0 [] []) falseE
            , ECoLam (TVar n0) (TPro n2 n1 [] []) trueE
            ]
        )

-- | @predR :: foreach (n :: Nat) -> Nat@ using 'ECaseR'.
predRE :: Expr
predRE =
    ELamR
        ModeP
        Required
        TMultMany
        natTy
        ( ECaseR
            TMultMany
            (TVar n0)
            (EVar n0)
            (CoRefl (TVar n0))
            natTy
            [ ECoLam (TVar n0) (TPro n4 n0 [] []) zE
            , ELamR ModeP Required TMultMany natTy (ECoLam (TVar n1) (TPro n4 n1 [] [TVar n0]) (EVar n1))
            ]
        )

-- | Higher-order @applyTwice :: (Nat -> Nat) -> Nat -> Nat@.
applyTwiceE :: Expr
applyTwiceE = ELam ModeP TMultMany (arr natTy natTy) (ELam ModeP TMultMany natTy (EApp (EVar n1) (EApp (EVar n1) (EVar n0))))

-- | Erased index quantifier @idxId :: forall (n :: Nat) -> Nat -> Nat@.
idxIdE :: Expr
idxIdE = ETLam ModeP (KTy natTy) (ELam ModeP TMultMany natTy (sE (EVar n0)))

--------------------------------------------------------------------------------
-- Layer-2 primitive-recursive Nat programs
--------------------------------------------------------------------------------

-- | @double :: Nat -> Nat@
doubleE :: Expr
doubleE =
    EFix
        (arr natTy natTy)
        ( ELam
            ModeP
            TMultMany
            natTy
            ( ECase
                TMultMany
                (EVar n0)
                natTy
                [ zE
                , ELam ModeP TMultMany natTy (sE (sE (EApp (EVar n2) (EVar n0))))
                ]
            )
        )

-- | Curried @plus :: Nat -> Nat -> Nat@ (@DepPlus.plus@).
plusE :: Expr
plusE =
    EFix
        (arr natTy (arr natTy natTy))
        ( ELam
            ModeP
            TMultMany
            natTy
            ( ECase
                TMultMany
                (EVar n0)
                (arr natTy natTy)
                [ ELam ModeP TMultMany natTy (EVar n0)
                , ELam ModeP TMultMany natTy (ELam ModeP TMultMany natTy (sE (EApp (EApp (EVar n3) (EVar n1)) (EVar n0))))
                ]
            )
        )

-- | Nested primitive-recursive @mul :: Nat -> Nat -> Nat@ calling @plus@.
mulE :: Expr
mulE =
    EFix
        (arr natTy (arr natTy natTy))
        ( ELam
            ModeP
            TMultMany
            natTy
            ( ECase
                TMultMany
                (EVar n0)
                (arr natTy natTy)
                [ ELam ModeP TMultMany natTy zE
                , ELam ModeP TMultMany natTy (ELam ModeP TMultMany natTy (EApp (EApp plusE (EVar n0)) (EApp (EApp (EVar n3) (EVar n1)) (EVar n0))))
                ]
            )
        )

{- | Retained 'ECaseR' primitive recursion @deep :: foreach (n :: Nat) -> Tag n@
(@DepTag.deep@): @deep Z = MkTag True@, @deep (S m) = MkTag (case deep m of MkTag b -> not b)@.
-}
deepE :: Expr
deepE =
    EFix
        (TPi ModeP Required TMultMany natTy (tagTy (TVar n0)))
        ( ELamR
            ModeP
            Required
            TMultMany
            natTy
            ( ECaseR
                TMultMany
                (TVar n0)
                (EVar n0)
                (CoRefl (TVar n0))
                (tagTy (TVar n0))
                [ ECoLam (TVar n0) (TPro n4 n0 [] []) (mkTagE (TVar n1) trueE)
                , ELamR
                    ModeP
                    Required
                    TMultMany
                    natTy
                    ( ECoLam
                        (TVar n1)
                        (TPro n4 n1 [] [TVar n0])
                        ( mkTagE
                            (TVar n2)
                            ( ECase
                                TMultMany
                                (EApp (EVar n3) (EVar n1))
                                boolTy
                                [ELam ModeP TMultMany boolTy (EApp notBoolE (EVar n0))]
                            )
                        )
                    )
                ]
            )
        )

--------------------------------------------------------------------------------
-- Negative control signatures and terms
--------------------------------------------------------------------------------

-- | Soundness Guard #1: self-recursive wrapper @data Loop = MkLoop Loop@.
sigLoop :: Sig
sigLoop = [MkDecl [] [MkCon [SField TMultMany (TCon n0)]]]

-- | Soundness Guard #1: mutually cyclic wrappers @data A = MkA B; data B = MkB A@.
sigMutualWrap :: Sig
sigMutualWrap =
    [ MkDecl [] [MkCon [SField TMultMany (TCon n1)]]
    , MkDecl [] [MkCon [SField TMultMany (TCon n0)]]
    ]

-- | Multi-field ADT @Pair@ and recursive @List@ (outside monomorphic System T).
sigPairList :: Sig
sigPairList =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
    , MkDecl [] [MkCon [SField TMultMany (TCon n0), SField TMultMany (TCon n0)]]
    , MkDecl [KType] [MkCon [], MkCon [SField TMultMany (TVar n0), SField TMultMany (TApp (TCon n2) (TVar n1))]]
    ]

--------------------------------------------------------------------------------
-- Test runners
--------------------------------------------------------------------------------

checkLayer1Nat :: Sig -> Expr -> SysTTyDesc -> Int -> Bool
checkLayer1Nat sig e wantDesc wantN = case checkClosed sig e of
    Nothing -> False
    Just (Checked ws ty dh) -> case recognizeClosedSystemT sig e ty ws dh of
        Nothing -> False
        Just (MkRecognizedLogicalSysT dl frag) ->
            let cs = compileSystemT sig e ty dl frag
                iotaOk = case compileSystemTToIota sig e ty dl frag of
                    Just (MkCompiledIotaResult _ _ nI _ numI _ stI) ->
                        natToInt nI == wantN && numLen numI >= 0 && iotaStepsLen stI >= 0
                    Nothing -> False
                extOk = case compileSystemTExtToIota sig e ty dh (embedLayer1ToExt frag) of
                    Just (MkCompiledIotaResult _ _ nE _ _ _ _) -> natToInt nE == wantN
                    Nothing -> False
             in forceAdeqNat e wantDesc cs wantN && iotaOk && extOk

checkLayer1Recognized :: Sig -> Expr -> Bool
checkLayer1Recognized sig e = case checkClosed sig e of
    Nothing -> False
    Just (Checked ws ty dh) -> case recognizeClosedSystemT sig e ty ws dh of
        Nothing -> False
        Just (MkRecognizedLogicalSysT dl frag) ->
            case compileSystemT sig e ty dl frag of
                MkCompiledSysT _ _ _ _ hSys _ -> hSys `seq` True

checkLayer2Core :: Sig -> Expr -> SysTTyDesc -> Int -> Bool
checkLayer2Core sig e wantDesc wantN = case checkClosed sig e of
    Nothing -> False
    Just (Checked ws ty dh) ->
        let rejL1 = case recognizeClosedSystemT sig e ty ws dh of
                Nothing -> True
                Just _ -> False
         in case recognizeClosedSystemTExt sig e ty ws dh of
                Nothing -> False
                Just extFrag ->
                    let cs = compileSystemTExt sig e ty dh extFrag
                     in rejL1 && forceAdeqCore e wantDesc cs wantN

checkLayer2Nat :: Sig -> Expr -> SysTTyDesc -> Int -> Bool
checkLayer2Nat sig e wantDesc wantN = case checkClosed sig e of
    Nothing -> False
    Just (Checked ws ty dh) ->
        let rejL1 = case recognizeClosedSystemT sig e ty ws dh of
                Nothing -> True
                Just _ -> False
         in case recognizeClosedSystemTExt sig e ty ws dh of
                Nothing -> False
                Just extFrag ->
                    let cs = compileSystemTExt sig e ty dh extFrag
                        iotaOk = case compileSystemTExtToIota sig e ty dh extFrag of
                            Just (MkCompiledIotaResult _ _ nI _ numI _ stI) ->
                                natToInt nI == wantN && numLen numI >= 0 && iotaStepsLen stI >= 0
                            Nothing -> False
                     in rejL1 && forceAdeqNat e wantDesc cs wantN && iotaOk

checkRejectedBoth :: Sig -> Expr -> Bool
checkRejectedBoth sig e = case checkClosed sig e of
    Nothing -> False
    Just (Checked ws ty dh) ->
        let rej1 = case recognizeClosedSystemT sig e ty ws dh of
                Nothing -> True
                Just _ -> False
            rej2 = case recognizeClosedSystemTExt sig e ty ws dh of
                Nothing -> True
                Just _ -> False
         in rej1 && rej2

--------------------------------------------------------------------------------
-- Test suite
--------------------------------------------------------------------------------

-- | Full test suite for "DHCore.Dep.Hilbert.SystemTCompile".
systemTCompileTests :: List (Tuple2 String Bool)
systemTCompileTests =
    [
        ( "checkSysTSig classifies Void, Unit, Bool, Ordering, Nat, Tag, Age/TagW newtypes, AgeBox, EqNat"
        , case wfSig sigRich of
            Nothing -> False
            Just ws -> case checkLogicalSig sigRich of
                Nothing -> False
                Just ls -> case checkSysTSig sigRich (mkLogicalWfSig sigRich ws ls) of
                    MkRecognizedSysTSig _ tbl _ _ _ _ ->
                        lookupDeclDesc tbl n0 == Just (SDEnum n0 [])
                            && lookupDeclDesc tbl n1 == Just (SDEnum n1 [[]])
                            && lookupDeclDesc tbl n2 == Just (SDEnum n2 [[], []])
                            && lookupDeclDesc tbl n3 == Just (SDEnum n3 [[], [], []])
                            && lookupDeclDesc tbl n4 == Just SDNat
                            && lookupDeclDesc tbl n5 == Just (SDWrap [TagTm] (TDEnum n2 n2 [[], []]))
                            && lookupDeclDesc tbl n6 == Nothing
                            && lookupDeclDesc tbl n7 == Nothing
                            && lookupDeclDesc tbl n8 == Just (SDWrap [TagTm] (TDNat n4))
                            && lookupDeclDesc tbl n9 == Just (SDEnum n1 [[TagCo]])
        )
    ,
        ( "Soundness Guard #1: checkSysTSig skips self-recursive wrapper data Loop = MkLoop Loop"
        , case wfSig sigLoop of
            Nothing -> False
            Just ws -> case checkLogicalSig sigLoop of
                Nothing -> False
                Just ls -> case checkSysTSig sigLoop (mkLogicalWfSig sigLoop ws ls) of
                    MkRecognizedSysTSig _ tbl _ _ _ _ ->
                        lookupDeclDesc tbl n0 == Nothing
        )
    ,
        ( "Soundness Guard #1: mutually cyclic wrappers A / B rejected at LogicalSig gate and both compiler layers"
        , case wfSig sigMutualWrap of
            Nothing -> False
            Just _ ->
                ( case checkLogicalSig sigMutualWrap of
                    Nothing -> True
                    Just _ -> False
                )
                    && checkRejectedBoth sigMutualWrap (ELam ModeP TMultMany (TCon n0) (EVar n0))
        )
    ,
        ( "Layer 1 recognizes and compiles all 8 DepTag functions (tag, tagSucc, keep, twice, retag, tagTwo, twiceOne, isZero)"
        , checkLayer1Recognized sigRich isZeroE
            && checkLayer1Recognized sigRich tagE
            && checkLayer1Recognized sigRich tagSuccE
            && checkLayer1Recognized sigRich keepE
            && checkLayer1Recognized sigRich twiceE
            && checkLayer1Recognized sigRich retagE
            && checkLayer1Nat sigRich tagTwoE (TDWrap n5 [TagTm] (TDEnum n2 n2 [[], []])) 1
            && checkLayer1Nat sigRich twiceOneE (TDWrap n5 [TagTm] (TDEnum n2 n2 [[], []])) 1
            && checkLayer1Nat sigRich (EApp isZeroE (natE 0)) (TDEnum n2 n2 [[], []]) 0
            && checkLayer1Nat sigRich (EApp isZeroE (natE 2)) (TDEnum n2 n2 [[], []]) 1
            && checkLayer1Nat sigRich (EApp (EApp retagE (natE 0)) (EApp tagE (natE 0))) (TDWrap n5 [TagTm] (TDEnum n2 n2 [[], []])) 0
        )
    ,
        ( "Layer 1 compiles Void vacuous match, Unit match, and 3-way Ordering switch end-to-end to Iota"
        , checkLayer1Recognized sigRich (ELam ModeP TMultMany voidTy (ECase TMultMany (EVar n0) natTy []))
            && checkLayer1Nat sigRich (ECase TMultMany unitE natTy [natE 2]) (TDNat n4) 2
            && checkLayer1Nat sigRich (ECase TMultMany eqE natTy [natE 0, natE 1, natE 2]) (TDNat n4) 1
            && checkLayer1Nat sigRich (ECase TMultMany gtE natTy [natE 0, natE 1, natE 2]) (TDNat n4) 2
            && checkLayer1Nat sigRich (ECase TMultMany (reflNatE (TPro n4 n0 [] [])) natTy [ECoLam (TPro n4 n0 [] []) (TPro n4 n0 [] []) (natE 3)]) (TDNat n4) 3
        )
    ,
        ( "Layer 1 compiles Matchability elimination (Matchable -> 1, Unmatchable -> 2) end-to-end to Iota"
        , checkLayer1Nat sigRich (ECaseMatch (EMatch Matchable) natTy (natE 1) (natE 2)) (TDNat n4) 1
            && checkLayer1Nat sigRich (ECaseMatch (EMatch Unmatchable) natTy (natE 1) (natE 2)) (TDNat n4) 2
        )
    ,
        ( "Layer 1 compiles acyclic newtypes (Age, TagW via ECastR) and algebraic wrapper over newtype (AgeBox)"
        , checkLayer1Nat sigRich (unAgeE (mkAgeE (natE 3))) (TDNat n4) 3
            && checkLayer1Nat sigRich (unTagWE (TPro n4 n0 [] []) (mkTagWE (TPro n4 n0 [] []) (EApp tagE (natE 0)))) (TDWrap n5 [TagTm] (TDEnum n2 n2 [[], []])) 0
            && checkLayer1Nat sigRich (ECase TMultMany (mkAgeBoxE (mkAgeE (natE 4))) natTy [ELam ModeP TMultMany ageTy (unAgeE (EVar n0))]) (TDNat n4) 4
        )
    ,
        ( "Layer 1 compiles ELet, higher-order applyTwice, retained ECaseR (notR/predR), and erased ETLam/ETApp"
        , checkLayer1Nat sigRich (ELet TMultMany natTy (natE 2) (sE (EVar n0))) (TDNat n4) 3
            && checkLayer1Nat sigRich (EApp (EApp applyTwiceE (ELam ModeP TMultMany natTy (sE (EVar n0)))) (natE 1)) (TDNat n4) 3
            && checkLayer1Nat sigRich (EApp notRE trueE) (TDEnum n2 n2 [[], []]) 1
            && checkLayer1Nat sigRich (EApp predRE (natE 3)) (TDNat n4) 2
            && checkLayer1Nat sigRich (EApp (ETApp idxIdE (TPro n4 n0 [] [])) (natE 2)) (TDNat n4) 3
        )
    ,
        ( "Layer 2 compiles double 3 = 6 end-to-end (rejected by Layer 1, verified RAdeq + HaltsNat + Iota)"
        , checkLayer2Nat sigRich (EApp doubleE (natE 3)) (TDNat n4) 6
        )
    ,
        ( "Layer 2 compiles DepPlus.plus 2 3 = 5 end-to-end (rejected by Layer 1, verified RAdeq + HaltsNat + Iota)"
        , checkLayer2Nat sigRich (EApp (EApp plusE (natE 2)) (natE 3)) (TDNat n4) 5
        )
    ,
        ( "Layer 2 compiles nested primitive-recursive mul (2 * 2 = 4 to Iota, 2 * 3 = 6 RAdeq + HaltsNat + Lam)"
        , checkLayer2Nat sigRich (EApp (EApp mulE (natE 2)) (natE 2)) (TDNat n4) 4
            && checkLayer2Core sigRich (EApp (EApp mulE (natE 2)) (natE 3)) (TDNat n4) 6
        )
    ,
        ( "Layer 2 compiles DepTag.deep (retained ECaseR primitive recursion): deep 0/1 to Iota, deep 2/3 RAdeq + HaltsNat + Lam"
        , checkLayer2Nat sigRich (EApp deepE (natE 0)) (TDWrap n5 [TagTm] (TDEnum n2 n2 [[], []])) 0
            && checkLayer2Nat sigRich (EApp deepE (natE 1)) (TDWrap n5 [TagTm] (TDEnum n2 n2 [[], []])) 1
            && checkLayer2Core sigRich (EApp deepE (natE 2)) (TDWrap n5 [TagTm] (TDEnum n2 n2 [[], []])) 0
            && checkLayer2Core sigRich (EApp deepE (natE 3)) (TDWrap n5 [TagTm] (TDEnum n2 n2 [[], []])) 1
        )
    ,
        ( "Negative control: Omega via negative newtype (no Y_Tromp) rejected by both Layer 1 and Layer 2"
        , ( case recognizeClosedSystemT negNewtypeSig negNewtypeVoidExpr (TCon Zero) wfNegNewtypeSig negNewtypeInhabitsVoid of
                Nothing -> True
                Just _ -> False
          )
            && ( case recognizeClosedSystemTExt negNewtypeSig negNewtypeVoidExpr (TCon Zero) wfNegNewtypeSig negNewtypeInhabitsVoid of
                    Nothing -> True
                    Just _ -> False
               )
        )
    ,
        ( "Negative control: Omega via negative datatype (no Y_Tromp) rejected by both Layer 1 and Layer 2"
        , ( case recognizeClosedSystemT negDataSig negDataVoidExpr (TCon Zero) wfNegDataSig negDataInhabitsVoid of
                Nothing -> True
                Just _ -> False
          )
            && ( case recognizeClosedSystemTExt negDataSig negDataVoidExpr (TCon Zero) wfNegDataSig negDataInhabitsVoid of
                    Nothing -> True
                    Just _ -> False
               )
        )
    ,
        ( "Negative control: efixInhabitsVoid rejected by both Layer 1 and Layer 2"
        , ( case recognizeClosedSystemT voidSig efixVoidExpr (TCon Zero) wfVoidSig efixInhabitsVoid of
                Nothing -> True
                Just _ -> False
          )
            && ( case recognizeClosedSystemTExt voidSig efixVoidExpr (TCon Zero) wfVoidSig efixInhabitsVoid of
                    Nothing -> True
                    Just _ -> False
               )
        )
    ,
        ( "Negative control (Guard #1): terms constructing/eliminating self-recursive Loop rejected by both layers"
        , checkRejectedBoth sigLoop (ELam ModeP TMultMany (TCon n0) (ECon n0 n0 [] [TagTm] [] [] [EVar n0]))
            && checkRejectedBoth sigLoop (ELam ModeP TMultMany (TCon n0) (ECase TMultMany (EVar n0) (TCon n0) [ELam ModeP TMultMany (TCon n0) (EVar n0)]))
        )
    ,
        ( "Negative control: non-Nat EFix on Bool rejected by both Layer 1 and Layer 2"
        , checkRejectedBoth sigRich (EFix (arr boolTy boolTy) (ELam ModeP TMultMany boolTy (EApp (EVar n1) (EVar n0))))
        )
    ,
        ( "Negative control (Guard #2): f in zero branch rejected by both Layer 1 and Layer 2"
        , checkRejectedBoth
            sigRich
            ( EFix
                (arr natTy natTy)
                (ELam ModeP TMultMany natTy (ECase TMultMany (EVar n0) natTy [EApp (EVar n1) zE, ELam ModeP TMultMany natTy zE]))
            )
        )
    ,
        ( "Negative control (Guard #2): unapplied f in step branch rejected by both Layer 1 and Layer 2"
        , checkRejectedBoth
            sigRich
            ( EFix
                (arr natTy natTy)
                ( ELam
                    ModeP
                    TMultMany
                    natTy
                    ( ECase
                        TMultMany
                        (EVar n0)
                        natTy
                        [ zE
                        , ELam ModeP TMultMany natTy (EApp (ELam ModeP TMultMany (arr natTy natTy) (EApp (EVar n0) (EVar n1))) (EVar n2))
                        ]
                    )
                )
            )
        )
    ,
        ( "Negative control (Guard #2): non-decreasing f (S m) in step branch rejected by both layers"
        , checkRejectedBoth
            sigRich
            ( EFix
                (arr natTy natTy)
                (ELam ModeP TMultMany natTy (ECase TMultMany (EVar n0) natTy [zE, ELam ModeP TMultMany natTy (EApp (EVar n2) (sE (EVar n0)))]))
            )
        )
    ,
        ( "Negative control (Guard #2): f n (outer scrutinee instead of predecessor m) rejected by both layers"
        , checkRejectedBoth
            sigRich
            ( EFix
                (arr natTy natTy)
                (ELam ModeP TMultMany natTy (ECase TMultMany (EVar n0) natTy [zE, ELam ModeP TMultMany natTy (EApp (EVar n2) (EVar n1))]))
            )
        )
    ,
        ( "Negative control (Guard #2): 2-step recursion (half) rejected by both Layer 1 and Layer 2"
        , checkRejectedBoth
            sigRich
            ( EFix
                (arr natTy natTy)
                ( ELam
                    ModeP
                    TMultMany
                    natTy
                    ( ECase
                        TMultMany
                        (EVar n0)
                        natTy
                        [ zE
                        , ELam ModeP TMultMany natTy (ECase TMultMany (EVar n0) natTy [zE, ELam ModeP TMultMany natTy (sE (EApp (EVar n3) (EVar n0)))])
                        ]
                    )
                )
            )
        )
    ,
        ( "Negative control: Level-1 polymorphism (ETLam ModeP KType), multi-field Pair, List, and ELit rejected by both layers"
        , checkRejectedBoth sigRich (ETLam ModeP KType (ELam ModeP TMultMany (TVar n0) (EVar n0)))
            && checkRejectedBoth sigRich (ELit (LInt (Nonnegative (B1 BZero))))
            && checkRejectedBoth sigPairList (ECon n1 n0 [] [TagTm, TagTm] [] [] [ECon n0 n0 [] [] [] [] [], ECon n0 n0 [] [] [] [] []])
            && checkRejectedBoth sigPairList (ECon n2 n0 [TCon n0] [] [] [] [])
        )
    ,
        ( "Layer 1 recognizeLogicalSystemT directly accepts LogicalWfSig + HasType on retag"
        , case checkClosed sigRich (EApp (EApp retagE (natE 0)) (EApp tagE (natE 0))) of
            Nothing -> False
            Just (Checked ws ty dh) -> case checkLogicalSig sigRich of
                Nothing -> False
                Just ls -> case recognizeLogicalSystemT sigRich (EApp (EApp retagE (natE 0)) (EApp tagE (natE 0))) ty (mkLogicalWfSig sigRich ws ls) dh of
                    Just _ -> True
                    Nothing -> False
        )
    ,
        ( "Strong normalization (SNT): steps non-WHNF interior redexes under TSucc, in discarded TK arg, and inside all TRec args"
        , let okUnderSucc =
                case snStep
                    ( sysTStronglyNormalizes
                        (BS.TApp BS.TSucc (BS.TApp (BS.TApp BS.TK BS.TZ) (BS.TApp BS.TSucc BS.TZ)))
                        BS.TNat
                        ( HTApp
                            (Is BS.TNat)
                            HTSucc
                            ( HTApp
                                (Is BS.TNat)
                                (HTApp (Is BS.TNat) (HTK (Is BS.TNat) (Is BS.TNat)) HTZ)
                                (HTApp (Is BS.TNat) HTSucc HTZ)
                            )
                        )
                    )
                    (FTStepAppR FTStepK) of
                    Acc _ -> True

              okDisc =
                case snStep
                    ( snStep
                        ( snStep
                            ( snStep
                                ( sysTStronglyNormalizes
                                    (BS.TApp (BS.TApp BS.TK BS.TZ) (BS.TApp (BS.TApp (BS.TApp BS.TRec BS.TZ) (BS.TApp BS.TK BS.TSucc)) (BS.TApp BS.TSucc BS.TZ)))
                                    BS.TNat
                                    ( HTApp
                                        (Is BS.TNat)
                                        (HTApp (Is BS.TNat) (HTK (Is BS.TNat) (Is BS.TNat)) HTZ)
                                        ( HTApp
                                            (Is BS.TNat)
                                            ( HTApp
                                                (Is (BS.TArr BS.TNat (BS.TArr BS.TNat BS.TNat)))
                                                (HTApp (Is BS.TNat) (HTRec (Is BS.TNat)) HTZ)
                                                (HTApp (Is (BS.TArr BS.TNat BS.TNat)) (HTK (Is (BS.TArr BS.TNat BS.TNat)) (Is BS.TNat)) HTSucc)
                                            )
                                            (HTApp (Is BS.TNat) HTSucc HTZ)
                                        )
                                    )
                                )
                                (FTStepAppR FTStepRecS)
                            )
                            (FTStepAppR (FTStepAppL FTStepK))
                        )
                        (FTStepAppR (FTStepAppR FTStepRecZ))
                    )
                    FTStepK of
                    Acc _ -> True

              okRecInterior =
                case snStep
                    ( snStep
                        ( snStep
                            ( snStep
                                ( snStep
                                    ( snStep
                                        ( sysTStronglyNormalizes
                                            ( BS.TApp
                                                ( BS.TApp
                                                    (BS.TApp BS.TRec (BS.TApp (BS.TApp BS.TK BS.TZ) BS.TZ))
                                                    (BS.TApp (BS.TApp BS.TK (BS.TApp BS.TK BS.TSucc)) BS.TZ)
                                                )
                                                (BS.TApp BS.TSucc (BS.TApp (BS.TApp BS.TK BS.TZ) BS.TZ))
                                            )
                                            BS.TNat
                                            ( HTApp
                                                (Is BS.TNat)
                                                ( HTApp
                                                    (Is (BS.TArr BS.TNat (BS.TArr BS.TNat BS.TNat)))
                                                    ( HTApp
                                                        (Is BS.TNat)
                                                        (HTRec (Is BS.TNat))
                                                        (HTApp (Is BS.TNat) (HTApp (Is BS.TNat) (HTK (Is BS.TNat) (Is BS.TNat)) HTZ) HTZ)
                                                    )
                                                    ( HTApp
                                                        (Is BS.TNat)
                                                        ( HTApp
                                                            (Is (BS.TArr BS.TNat (BS.TArr BS.TNat BS.TNat)))
                                                            (HTK (Is (BS.TArr BS.TNat (BS.TArr BS.TNat BS.TNat))) (Is BS.TNat))
                                                            (HTApp (Is (BS.TArr BS.TNat BS.TNat)) (HTK (Is (BS.TArr BS.TNat BS.TNat)) (Is BS.TNat)) HTSucc)
                                                        )
                                                        HTZ
                                                    )
                                                )
                                                ( HTApp
                                                    (Is BS.TNat)
                                                    HTSucc
                                                    (HTApp (Is BS.TNat) (HTApp (Is BS.TNat) (HTK (Is BS.TNat) (Is BS.TNat)) HTZ) HTZ)
                                                )
                                            )
                                        )
                                        (FTStepAppL (FTStepAppL (FTStepAppR FTStepK)))
                                    )
                                    (FTStepAppL (FTStepAppR FTStepK))
                                )
                                (FTStepAppR (FTStepAppR FTStepK))
                            )
                            FTStepRecS
                        )
                        (FTStepAppL FTStepK)
                    )
                    (FTStepAppR FTStepRecZ) of
                    Acc _ -> True
           in okUnderSucc && okDisc && okRecInterior
        )
    ,
        ( "Strong normalization (SNTOpen): open System T term with free variables steps along interior and outer full paths"
        , let okInnerThenOuter =
                case forceSNOpenStep
                    ( forceSNOpenStep
                        ( openSysTStronglyNormalizes
                            [BS.TNat, BS.TNat]
                            (TOApp (TOApp TOK (TOVar Zero)) (TOApp (TOApp TOK TOZ) (TOVar (Succ Zero))))
                            BS.TNat
                            ( HTOApp
                                (Is BS.TNat)
                                (Is BS.TNat)
                                (HTOApp (Is BS.TNat) (Is (BS.TArr BS.TNat BS.TNat)) (HTOK (Is BS.TNat) (Is BS.TNat)) (HTOVar (Is BS.TNat) LHere))
                                ( HTOApp
                                    (Is BS.TNat)
                                    (Is BS.TNat)
                                    (HTOApp (Is BS.TNat) (Is (BS.TArr BS.TNat BS.TNat)) (HTOK (Is BS.TNat) (Is BS.TNat)) HTOZ)
                                    (HTOVar (Is BS.TNat) (LThere LHere))
                                )
                            )
                        )
                        (FTOStepAppR FTOStepK)
                    )
                    FTOStepK of
                    Acc _ -> True
              okOuterDirect =
                case forceSNOpenStep
                    ( openSysTStronglyNormalizes
                        [BS.TNat, BS.TNat]
                        (TOApp (TOApp TOK (TOVar Zero)) (TOApp (TOApp TOK TOZ) (TOVar (Succ Zero))))
                        BS.TNat
                        ( HTOApp
                            (Is BS.TNat)
                            (Is BS.TNat)
                            (HTOApp (Is BS.TNat) (Is (BS.TArr BS.TNat BS.TNat)) (HTOK (Is BS.TNat) (Is BS.TNat)) (HTOVar (Is BS.TNat) LHere))
                            ( HTOApp
                                (Is BS.TNat)
                                (Is BS.TNat)
                                (HTOApp (Is BS.TNat) (Is (BS.TArr BS.TNat BS.TNat)) (HTOK (Is BS.TNat) (Is BS.TNat)) HTOZ)
                                (HTOVar (Is BS.TNat) (LThere LHere))
                            )
                        )
                    )
                    FTOStepK of
                    Acc _ -> True
           in okInnerThenOuter && okOuterDirect
        )
    ,
        ( "Strong normalization (compileSystemTSN / compileSystemTExtSN): Layer 1 + Layer 2 functions and full whnfStepsToFullSteps paths"
        , checkCompiledLayer1SN sigRich isZeroE
            && checkCompiledLayer1SN sigRich tagE
            && checkCompiledLayer1SN sigRich applyTwiceE
            && checkCompiledLayer1NatSN sigRich tagTwoE 1
            && checkCompiledLayer1NatSN sigRich twiceOneE 1
            && checkCompiledLayer2SN sigRich doubleE
            && checkCompiledLayer2SN sigRich plusE
            && checkCompiledLayer2SN sigRich deepE
            && checkCompiledLayer2NatSN sigRich (EApp doubleE (natE 2)) 4
            && checkCompiledLayer2NatSN sigRich (EApp (EApp plusE (natE 2)) (natE 1)) 3
            && checkCompiledLayer2NatSN sigRich (EApp deepE (natE 1)) 1
        )
    ]
