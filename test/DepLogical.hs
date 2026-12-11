{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and proof-forcing tests for Slice 10a-1 logical soundness
("DHCore.Dep.Logical").

Tests cover:

  * Positive and negative 'checkLogicalSig' strict positivity and acyclic
    newtype controls (including 'Void', 'Unit', 'Bool', 'Nat', 'List',
    'Tree', 'Vec', 'Eq', 'Tag', 'Cmp', 'Age', 'Endo', 'TagW', 'AgeBox',
    'BoxInt', negative datatypes, negative/cyclic newtypes, double negation,
    impredicative existentials, type families, and higher-kinded parameters).
  * 'logicalToHasType', 'logicalNormalize', 'logicalNormalizeRuntime',
    'logicalNormalizeNeed', 'logicalCanonicalData', 'logicalCanonicalMatch',
    'logicalCanonicalPrim', and 'reifyClosed' on Level-0 and Level-1 terms.
  * 'logicalConsistent' and 'logicalConsistentApp' plus forcing all three
    unconstrained-'HasType' necessity counterexamples ('efixInhabitsVoid',
    'negNewtypeInhabitsVoid', 'negDataInhabitsVoid').
-}
module DepLogical (logicalTests) where

import DHCore.Dep.Check (wfSig)
import DHCore.Dep.Desc (FreshArg4 (..), FreshArgs4 (..), FreshTm4 (..))
import DHCore.Dep.EraseThm.CallByNeed (flatten)
import DHCore.Dep.EraseThm.CallByNeed.Adequacy (NeedCompleteResult (..))
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..))
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Fresh (FreshTy (..), FreshTyView (..), LetIndexOk (..), Neq (..), fEEMatch, fTyTArr, fTyTCon, fTyTMultMany, fTyTPrim, fTyTTm, fTyVar, freshTyView)
import DHCore.Dep.Logical (
    CanonicalData (..),
    CanonicalMatch (..),
    CanonicalPrim (..),
    Level (..),
    LogicalAltsOk (..),
    LogicalAltsROk (..),
    LogicalHasType (..),
    LogicalKArgs (..),
    LogicalKind (..),
    LogicalLitBranches (..),
    LogicalNF (..),
    LogicalRuntimeType (..),
    LogicalSlotsOk (..),
    LogicalWfIdxKind (..),
    LogicalWfSig (..),
    NeedNormalizes (..),
    NormalizesTo (..),
    RNormalizes (..),
    VoidSig,
    checkLogicalSig,
    efixInhabitsVoid,
    logicalCanonicalData,
    logicalCanonicalMatch,
    logicalCanonicalPrim,
    logicalConsistent,
    logicalConsistentApp,
    logicalNormalize,
    logicalNormalizeNeed,
    logicalNormalizeRuntime,
    logicalToHasType,
    mkLogicalWfSig,
    negDataInhabitsVoid,
    negDataSig (..),
    negNewtypeInhabitsVoid,
    negNewtypeSig (..),
    reifyClosed,
    voidSig (..),
    wfVoidSig,
 )
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), FieldsOf (..), Is (..), Lookup (..), MultProd (..), Sig, Slot (..), lookupAlgInd)
import DHCore.Dep.Step (Star (..))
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
    tConApp (..),
 )
import DHCore.Dep.Typing (
    Apart (..),
    CoHas (..),
    FieldMultsOk (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    KFields (..),
    LookupEntry (..),
    RCoHas (..),
    SlotMultsOk (..),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (ltZeroSucc)
import Data.Type.Equality ((:~:) (Refl))
import FunExtGroundArrow (checkClosedLogicalGround)
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Local smart constructor for 'FreshTy' on 'TApp'.
fTyTApp :: FreshTy x a0 -> FreshTy x a1 -> FreshTy x (TApp a0 a1)
fTyTApp fr0 fr1 = case freshTyView fr0 of
    FreshTyView a0 p0 -> case freshTyView fr1 of
        FreshTyView a1 p1 ->
            FreshTy (TApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4)))

-- | Small Peano indices @0@ through @10@ for non-dependent term construction.
n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10 :: Nat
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
n10 = Succ n9

-- | Unmatchable arrow flag (type-level alias).
type Unm = TTm (EMatch Unmatchable)

-- | Value-level unmatchable arrow flag.
unm :: Ty
unm = TTm (EMatch Unmatchable)

{- | Standard Slice 10a-1 test signature (type-level alias):
  0 = Void
  1 = Nat = Z | S Nat
  2 = Bool = True | False
  3 = Vec (a :: Type) (n :: Nat) = VNil | VCons
  4 = Age = newtype Nat
  5 = Endo (a :: Type) = newtype (a -> a)
  6 = BoxInt = MkBoxInt Int#
  7 = Tree (a :: Type) = Leaf a | Branch (Nat -> Tree a)
  8 = Tag (n :: Nat) = MkTag Bool
  9 = TagW (n :: Nat) = newtype (Tag n)
 10 = AgeBox = MkAgeBox Age
-}
type LogicalTestSig =
    [ MkDecl [] []
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]
    , MkDecl [] [MkCon [], MkCon []]
    , MkDecl
        [KType, KTy (TCon (Succ Zero))]
        [ MkCon [SEq (MkEqn (TVar Zero) (TPro (Succ Zero) Zero [] []))]
        , MkCon
            [ SEx (KTy (TCon (Succ Zero)))
            , SEq (MkEqn (TVar (Succ Zero)) (TPro (Succ Zero) (Succ Zero) [] [TVar Zero]))
            , SField TMultMany (TVar (Succ (Succ (Succ Zero))))
            , SField TMultMany (tConApp (Succ (Succ (Succ Zero))) [TVar (Succ (Succ (Succ (Succ Zero)))), TVar (Succ (Succ Zero))])
            ]
        ]
    , MkNewDecl [] (TCon (Succ Zero))
    , MkNewDecl [KType] (TArr ModeP Unm TMultMany (TVar Zero) (TVar Zero))
    , MkDecl [] [MkCon [SPrimField PInt]]
    , MkDecl
        [KType]
        [ MkCon [SField TMultMany (TVar Zero)]
        , MkCon [SField TMultMany (TArr ModeP Unm TMultMany (TCon (Succ Zero)) (tConApp (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) [TVar Zero]))]
        ]
    , MkDecl [KTy (TCon (Succ Zero))] [MkCon [SField TMultMany (TCon (Succ (Succ Zero)))]]
    , MkNewDecl [KTy (TCon (Succ Zero))] (tConApp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) [TVar Zero])
    , MkDecl [] [MkCon [SField TMultMany (TCon (Succ (Succ (Succ (Succ Zero)))))]]
    ]

-- | Check whether a signature is accepted by 'checkLogicalSig'.
isLogicalSig :: Sig -> Bool
isLogicalSig sig = case checkLogicalSig sig of
    Just _ -> True
    Nothing -> False

-- | Positive signature: @Unit@, @Bool@, @Nat@, @List a@, @Eq (x :: Nat) (y :: Nat)@, @Cmp (n :: Nat)@.
sigPositiveExtra :: Sig
sigPositiveExtra =
    [ MkDecl [] [MkCon []]
    , MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n2)]]
    , MkDecl [KType] [MkCon [], MkCon [SField TMultMany (TVar n0), SField TMultMany (tConApp n3 [TVar n1])]]
    , MkDecl [KTy (TCon n2), KTy (TCon n2)] [MkCon [SEq (MkEqn (TVar n1) (TVar n0))]]
    , MkDecl [KTy (TCon n2)] [MkCon [SField TMultMany (TCon n2), SEq (MkEqn (TVar n1) (TPro n2 n1 [] [TVar n0])), SField TMultMany (TCon n1)]]
    ]

-- | Negative control: direct cyclic newtype @newtype Loop = MkLoop Loop@.
sigCyclicNewtype :: Sig
sigCyclicNewtype = [MkNewDecl [] (TCon n0)]

-- | Negative control: mutually cyclic newtypes @newtype A = MkA B; newtype B = MkB A@.
sigMutualCyclicNewtype :: Sig
sigMutualCyclicNewtype = [MkNewDecl [] (TCon n1), MkNewDecl [] (TCon n0)]

-- | Negative control: double negation @data D = MkD ((D -> Void) -> Void)@.
sigDoubleNegData :: Sig
sigDoubleNegData =
    [ MkDecl [] []
    , MkDecl [] [MkCon [SField TMultMany (TArr ModeP unm TMultMany (TArr ModeP unm TMultMany (TCon n1) (TCon n0)) (TCon n0))]]
    ]

-- | Negative control: impredicative existential @data ExBad where MkExBad :: forall (b :: Type). (b ~ ExBad) => (b -> Void) -> ExBad@.
sigExKTypeBad :: Sig
sigExKTypeBad =
    [ MkDecl [] []
    , MkDecl
        []
        [ MkCon
            [ SEx KType
            , SEq (MkEqn (TVar n0) (TCon n1))
            , SField TMultMany (TArr ModeP unm TMultMany (TVar n1) (TCon n0))
            ]
        ]
    ]

-- | Negative control: type family declaration @MkFamilyDecl@.
sigFamilyDecl :: Sig
sigFamilyDecl = [MkFamilyDecl [KType] ClosedEquations []]

-- | Negative control: GADT equality slot mentioning the datatype itself.
sigSelfEqData :: Sig
sigSelfEqData =
    [ MkDecl [] []
    , MkDecl [] [MkCon [SEq (MkEqn (TCon n1) (TCon n0))]]
    ]

-- | Negative control: higher-kinded parameter @data HK (f :: Type -> Type) = MkHK@.
sigHigherKindParam :: Sig
sigHigherKindParam = [MkDecl [KFun unm KType KType] [MkCon []]]

-- | Negative control: recursive newtype @Rec = MkRec (Rec -> Bool)@.
sigWithRecNewtype :: Sig
sigWithRecNewtype =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
    , MkDecl [] [MkCon [], MkCon []]
    , MkNewDecl [] (TArr ModeP unm TMultMany (TCon n2) (TCon n1))
    ]

-- | Built test signature carrying its retained 'Sig', equality to 'LogicalTestSig', and 'LogicalWfSig'.
data BuiltTestSig where
    BuiltTestSig :: foreach (sig :: Sig) -> sig :~: LogicalTestSig -> LogicalWfSig sig -> BuiltTestSig

-- | Construct 'LogicalWfSig' for 'LogicalTestSig' through 'wfSig' and 'checkLogicalSig'.
buildLogicalTestSig :: Maybe BuiltTestSig
buildLogicalTestSig =
    let go :: foreach (sig :: Sig) -> sig :~: LogicalTestSig -> Maybe BuiltTestSig
        go sig Refl = case wfSig sig of
            Nothing -> Nothing
            Just ws -> case checkLogicalSig sig of
                Nothing -> Nothing
                Just ls -> Just (BuiltTestSig sig Refl (mkLogicalWfSig sig ws ls))
     in go
            [ MkDecl [] []
            , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]
            , MkDecl [] [MkCon [], MkCon []]
            , MkDecl
                [KType, KTy (TCon (Succ Zero))]
                [ MkCon [SEq (MkEqn (TVar Zero) (TPro (Succ Zero) Zero [] []))]
                , MkCon
                    [ SEx (KTy (TCon (Succ Zero)))
                    , SEq (MkEqn (TVar (Succ Zero)) (TPro (Succ Zero) (Succ Zero) [] [TVar Zero]))
                    , SField TMultMany (TVar (Succ (Succ (Succ Zero))))
                    , SField TMultMany (tConApp (Succ (Succ (Succ Zero))) [TVar (Succ (Succ (Succ (Succ Zero)))), TVar (Succ (Succ Zero))])
                    ]
                ]
            , MkNewDecl [] (TCon (Succ Zero))
            , MkNewDecl [KType] (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))
            , MkDecl [] [MkCon [SPrimField PInt]]
            , MkDecl
                [KType]
                [ MkCon [SField TMultMany (TVar Zero)]
                , MkCon [SField TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (tConApp (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) [TVar Zero]))]
                ]
            , MkDecl [KTy (TCon (Succ Zero))] [MkCon [SField TMultMany (TCon (Succ (Succ Zero)))]]
            , MkNewDecl [KTy (TCon (Succ Zero))] (tConApp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) [TVar Zero])
            , MkDecl [] [MkCon [SField TMultMany (TCon (Succ (Succ (Succ (Succ Zero)))))]]
            ]
            Refl

-- | Check whether 'LogicalTestSig' builds through 'wfSig' and 'checkLogicalSig'.
hasLogicalTestSig :: Bool
hasLogicalTestSig = case buildLogicalTestSig of
    Nothing -> False
    Just _ -> True

-- | Count steps in a reduction trace.
stepLen :: Star step a b -> Nat
stepLen StarRefl = Zero
stepLen (StarStep _ rest) = Succ (stepLen rest)

-- | Common syntactic shorthands inside 'LogicalTestSig'.
type VoidTy = TCon Zero

type NatTy = TCon (Succ Zero)
type BoolTy = TCon (Succ (Succ Zero))
type AgeTy = TCon (Succ (Succ (Succ (Succ Zero))))
type EndoNatTy = tConApp (Succ (Succ (Succ (Succ (Succ Zero))))) [NatTy]
type BoxIntTy = TCon (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
type ProZ = TPro (Succ Zero) Zero [] []
type ProS i = TPro (Succ Zero) (Succ Zero) [] [i]
type ZeroE = ECon (Succ Zero) Zero [] [] [] [] []
type SuccE x = ECon (Succ Zero) (Succ Zero) [] [TagTm] [] [] [x]
type TrueE = ECon (Succ (Succ Zero)) Zero [] [] [] [] []
type FalseE = ECon (Succ (Succ Zero)) (Succ Zero) [] [] [] [] []

-- | Lookup helpers for 'LogicalTestSig'.
lVoid :: Lookup LogicalTestSig Zero (MkDecl [] [])
lVoid = LHere

lNat :: Lookup LogicalTestSig (Succ Zero) (MkDecl [] [MkCon [], MkCon [SField TMultMany NatTy]])
lNat = LThere LHere

lBool :: Lookup LogicalTestSig (Succ (Succ Zero)) (MkDecl [] [MkCon [], MkCon []])
lBool = LThere (LThere LHere)

lVec ::
    Lookup
        LogicalTestSig
        (Succ (Succ (Succ Zero)))
        ( MkDecl
            [KType, KTy NatTy]
            [ MkCon [SEq (MkEqn (TVar Zero) ProZ)]
            , MkCon
                [ SEx (KTy NatTy)
                , SEq (MkEqn (TVar (Succ Zero)) (ProS (TVar Zero)))
                , SField TMultMany (TVar (Succ (Succ (Succ Zero))))
                , SField TMultMany (tConApp (Succ (Succ (Succ Zero))) [TVar (Succ (Succ (Succ (Succ Zero)))), TVar (Succ (Succ Zero))])
                ]
            ]
        )
lVec = LThere (LThere (LThere LHere))

lAge :: Lookup LogicalTestSig (Succ (Succ (Succ (Succ Zero)))) (MkNewDecl [] NatTy)
lAge = LThere (LThere (LThere (LThere LHere)))

lEndo :: Lookup LogicalTestSig (Succ (Succ (Succ (Succ (Succ Zero))))) (MkNewDecl [KType] (TArr ModeP Unm TMultMany (TVar Zero) (TVar Zero)))
lEndo = LThere (LThere (LThere (LThere (LThere LHere))))

lBoxInt :: Lookup LogicalTestSig (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (MkDecl [] [MkCon [SPrimField PInt]])
lBoxInt = LThere (LThere (LThere (LThere (LThere (LThere LHere)))))

-- | Level-1 polymorphic identity: @/\(a :: Type). \(x :: a). x@.
type IdPolyE = ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))

type IdPolyTy = TAll ModeP Unm KType (TArr ModeP Unm TMultMany (TVar Zero) (TVar Zero))

dIdPoly :: LogicalHasType LogicalTestSig g L1 IdPolyE IdPolyTy
dIdPoly =
    LTyTLamType
        (LK0To1 (LKArr (KTm TyMatch Refl) KMultMany (LKVarT EHere) (LKVarT EHere)))
        ( LTyLam
            KMultMany
            (LKVarT EHere)
            (LTyVar EHere (LLiftedResult (LK0To1 (LKVarT (EThere EHere)))))
            (fTyVar (Succ Zero) (NeqLt ltZeroSucc))
        )

-- | Test 1: Level-1 polymorphic identity @(id \@Nat Z)@ normalizes at typed, erased, and call-by-need levels.
testPolyIdNorm :: Bool
testPolyIdNorm = case buildLogicalTestSig of
    Nothing -> False
    Just (BuiltTestSig sig Refl lws) ->
        let dApp :: LogicalHasType LogicalTestSig [] L1 (EApp (ETApp IdPolyE NatTy) ZeroE) NatTy
            dApp =
                LTyApp
                    (LTyTAppType dIdPoly (LKConApp (Is (Succ Zero)) (Is []) lNat LKArgsNil))
                    (LTyCon lNat LHere LKArgsNil LSlotsNil)
            okEmbed = derivSize (logicalToHasType sig dApp) /= 0
            okNorm = case logicalNormalize sig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon (Succ Zero))) (ECon (Succ Zero) Zero [] [] [] [] [])) (TCon (Succ Zero)) lws dApp of
                NormalizesTo v st _ -> v == ECon n1 n0 [] [] [] [] [] && stepLen st == n2
            okRun = case logicalNormalizeRuntime sig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon (Succ Zero))) (ECon (Succ Zero) Zero [] [] [] [] [])) (TCon (Succ Zero)) lws dApp of
                RNormalizes rv rsteps _ -> rv == RCon n2 n0 [] [] && stepLen rsteps == n2
            okNeed = case logicalNormalizeNeed sig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon (Succ Zero))) (ECon (Succ Zero) Zero [] [] [] [] [])) (TCon (Succ Zero)) lws dApp of
                NeedNormalizes _ _ _ (NeedCompleteResult (Is ans) _ _ _) -> flatten ans == RCon n2 n0 [] []
            okCanon = case logicalCanonicalData sig (Succ Zero) [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]] [] (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon (Succ Zero))) (ECon (Succ Zero) Zero [] [] [] [] [])) lws lNat dApp of
                CanonicalData j _ _ _ _ _ _ -> j == n0
            okReify = case reifyClosed sig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon (Succ Zero))) (ECon (Succ Zero) Zero [] [] [] [] [])) (TCon (Succ Zero)) lws dApp of
                NFValue v _ _ dv -> v == ECon n1 n0 [] [] [] [] [] && derivSize dv /= 0
         in okEmbed && okNorm && okRun && okNeed && okCanon && okReify

-- | Test 2: Level-1 @let@-polymorphism @let id = /\a. \x. x in id \@Nat (S Z)@.
testLetPolyNorm :: Bool
testLetPolyNorm = case buildLogicalTestSig of
    Nothing -> False
    Just (BuiltTestSig sig Refl lws) ->
        let dLet :: LogicalHasType LogicalTestSig [] L1 (ELet TMultMany IdPolyTy IdPolyE (EApp (ETApp (EVar Zero) NatTy) (SuccE ZeroE))) NatTy
            dLet =
                LTyLet
                    KMultMany
                    (LKAllType (KTm TyMatch Refl) (LK0To1 (LKArr (KTm TyMatch Refl) KMultMany (LKVarT EHere) (LKVarT EHere))))
                    dIdPoly
                    ( LTyApp
                        ( LTyTAppType
                            (LTyVar EHere (LLiftedResult (LKAllType (KTm TyMatch Refl) (LK0To1 (LKArr (KTm TyMatch Refl) KMultMany (LKVarT EHere) (LKVarT EHere))))))
                            (LKConApp (Is (Succ Zero)) (Is []) lNat LKArgsNil)
                        )
                        (LTyCon lNat (LThere LHere) LKArgsNil (LSlotsField (LTyCon lNat LHere LKArgsNil LSlotsNil) LSlotsNil))
                    )
                    (fTyTCon (Succ Zero))
                    LetIndexMany
            go ::
                foreach (e :: Expr) ->
                LogicalHasType LogicalTestSig [] L1 e NatTy ->
                Bool
            go e d =
                case logicalCanonicalData sig (Succ Zero) [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]] [] e lws lNat d of
                    CanonicalData j _ _ _ _ _ _ ->
                        j == n1
                            && case logicalNormalizeNeed sig e (TCon (Succ Zero)) lws d of
                                NeedNormalizes _ _ _ (NeedCompleteResult (Is ans) _ _ _) ->
                                    flatten ans == RCon n2 n1 [TagTm] [RCon n2 n0 [] []]
         in go
                (ELet TMultMany (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (EApp (ETApp (EVar Zero) (TCon (Succ Zero))) (ECon (Succ Zero) (Succ Zero) [] [TagTm] [] [] [ECon (Succ Zero) Zero [] [] [] [] []])))
                dLet

-- | Test 3: Level-0 retained lambda 'ELamR' + retained case 'ECaseR' (@isZeroR (S Z) -> False@).
testRetainedCaseRNorm :: Bool
testRetainedCaseRNorm = case buildLogicalTestSig of
    Nothing -> False
    Just (BuiltTestSig sig Refl lws) ->
        let kNat :: LogicalKind LogicalTestSig g L0 NatTy KType
            kNat = LKConApp (Is (Succ Zero)) (Is []) lNat LKArgsNil
            kBool :: LogicalKind LogicalTestSig g L0 BoolTy KType
            kBool = LKConApp (Is (Succ (Succ Zero))) (Is []) lBool LKArgsNil
            dIsZero ::
                LogicalHasType
                    LogicalTestSig
                    []
                    L0
                    ( ELamR
                        ModeP
                        Required
                        TMultMany
                        NatTy
                        ( ECaseR
                            TMultMany
                            (TVar Zero)
                            (EVar Zero)
                            (CoRefl (TVar Zero))
                            BoolTy
                            [ ECoLam (TVar Zero) ProZ TrueE
                            , ELamR ModeP Required TMultMany NatTy (ECoLam (TVar (Succ Zero)) (ProS (TVar Zero)) FalseE)
                            ]
                        )
                    )
                    (TArr ModeP Unm TMultMany NatTy BoolTy)
            dIsZero =
                LTyLamR
                    KMultMany
                    kNat
                    kBool
                    ( LTyCaseR
                        KMultMany
                        (LTyVarR EHere kNat)
                        (KVarR EHere)
                        (CRefl (KVarR EHere))
                        lNat
                        LKArgsNil
                        kBool
                        ( LAltsRCons
                            FieldsOfNil
                            FieldMultsNil
                            (LTyCoLam (KVarR EHere) (KPro (lookupAlgInd lNat) KArgsNil LHere FieldsOfNil KFieldsNil) kBool (LTyCon lBool LHere LKArgsNil LSlotsNil))
                            ( LAltsRCons
                                (FieldsOfCons FieldsOfNil)
                                (FieldMultsCons MPManyL FieldMultsNil)
                                ( LTyLamR
                                    KMultMany
                                    kNat
                                    (LKCoArr (KVarR (EThere EHere)) (KPro (lookupAlgInd lNat) KArgsNil (LThere LHere) (FieldsOfCons FieldsOfNil) (KFieldsCons (KVarR EHere) KFieldsNil)) kBool)
                                    (LTyCoLam (KVarR (EThere EHere)) (KPro (lookupAlgInd lNat) KArgsNil (LThere LHere) (FieldsOfCons FieldsOfNil) (KFieldsCons (KVarR EHere) KFieldsNil)) kBool (LTyCon lBool (LThere LHere) LKArgsNil LSlotsNil))
                                )
                                LAltsRNil
                            )
                        )
                    )
            dApp = LTyApp dIsZero (LTyCon lNat (LThere LHere) LKArgsNil (LSlotsField (LTyCon lNat LHere LKArgsNil LSlotsNil) LSlotsNil))
         in case logicalCanonicalData
                sig
                (Succ (Succ Zero))
                []
                [MkCon [], MkCon []]
                []
                ( EApp
                    ( ELamR
                        ModeP
                        Required
                        TMultMany
                        (TCon (Succ Zero))
                        ( ECaseR
                            TMultMany
                            (TVar Zero)
                            (EVar Zero)
                            (CoRefl (TVar Zero))
                            (TCon (Succ (Succ Zero)))
                            [ ECoLam (TVar Zero) (TPro (Succ Zero) Zero [] []) (ECon (Succ (Succ Zero)) Zero [] [] [] [] [])
                            , ELamR ModeP Required TMultMany (TCon (Succ Zero)) (ECoLam (TVar (Succ Zero)) (TPro (Succ Zero) (Succ Zero) [] [TVar Zero]) (ECon (Succ (Succ Zero)) (Succ Zero) [] [] [] [] []))
                            ]
                        )
                    )
                    (ECon (Succ Zero) (Succ Zero) [] [TagTm] [] [] [ECon (Succ Zero) Zero [] [] [] [] []])
                )
                lws
                lBool
                dApp of
                CanonicalData j _ _ _ _ _ _ -> j == n1

-- | Test 4: GADT @Vec@ @headVec@ with 'EAbsurd' in impossible @VNil@ branch applied to @VCons True VNil@.
testGadtHeadVec :: Bool
testGadtHeadVec = case buildLogicalTestSig of
    Nothing -> False
    Just (BuiltTestSig sig Refl lws) ->
        let kBool :: LogicalKind LogicalTestSig g L0 BoolTy KType
            kBool = LKConApp (Is (Succ (Succ Zero))) (Is []) lBool LKArgsNil
            kProZ :: HasKind LogicalTestSig g ProZ (KTy NatTy)
            kProZ = KPro (lookupAlgInd lNat) KArgsNil LHere FieldsOfNil KFieldsNil
            kProS1 :: HasKind LogicalTestSig g (ProS ProZ) (KTy NatTy)
            kProS1 = KPro (lookupAlgInd lNat) KArgsNil (LThere LHere) (FieldsOfCons FieldsOfNil) (KFieldsCons kProZ KFieldsNil)
            dVNil :: LogicalHasType LogicalTestSig [] L0 (ECon (Succ (Succ (Succ Zero))) Zero [BoolTy, ProZ] [TagCo] [] [RANom (CoRefl ProZ)] []) (tConApp (Succ (Succ (Succ Zero))) [BoolTy, ProZ])
            dVNil = LTyCon lVec LHere (LKArgsType kBool (LKArgsIdx kProZ LKArgsNil)) (LSlotsEq (CRefl kProZ) LSlotsNil)
            dVCons ::
                LogicalHasType
                    LogicalTestSig
                    []
                    L0
                    ( ECon
                        (Succ (Succ (Succ Zero)))
                        (Succ Zero)
                        [BoolTy, ProS ProZ]
                        [TagTyK, TagCo, TagTm, TagTm]
                        [ProZ]
                        [RANom (CoRefl (ProS ProZ))]
                        [TrueE, ECon (Succ (Succ (Succ Zero))) Zero [BoolTy, ProZ] [TagCo] [] [RANom (CoRefl ProZ)] []]
                    )
                    (tConApp (Succ (Succ (Succ Zero))) [BoolTy, ProS ProZ])
            dVCons =
                LTyCon
                    lVec
                    (LThere LHere)
                    (LKArgsType kBool (LKArgsIdx kProS1 LKArgsNil))
                    ( LSlotsExIdx
                        kProZ
                        ( LSlotsEq
                            (CRefl kProS1)
                            (LSlotsField (LTyCon lBool LHere LKArgsNil LSlotsNil) (LSlotsField dVNil LSlotsNil))
                        )
                    )
            dHead =
                LTyCase
                    KMultMany
                    dVCons
                    lVec
                    (LKArgsType kBool (LKArgsIdx kProS1 LKArgsNil))
                    (LLiftedResult kBool)
                    ( LAltsCons
                        (SlotMultsEq SlotMultsNil)
                        (LTyCoLam kProS1 kProZ kBool (LTyAbsurd (CVar EHere) (ApartPro (NeqGt ltZeroSucc)) kBool))
                        ( LAltsCons
                            (SlotMultsEx (SlotMultsEq (SlotMultsField MPManyL (SlotMultsField MPManyL SlotMultsNil))))
                            ( LTyTLamIdx
                                (LWIKTy (LKConApp (Is (Succ Zero)) (Is []) lNat LKArgsNil))
                                ( LKCoArr
                                    kProS1
                                    (KPro (lookupAlgInd lNat) KArgsNil (LThere LHere) (FieldsOfCons FieldsOfNil) (KFieldsCons (KVarT EHere) KFieldsNil))
                                    (LKArr (KTm TyMatch Refl) KMultMany kBool (LKArr (KTm TyMatch Refl) KMultMany (LKConApp (Is (Succ (Succ (Succ Zero)))) (Is [TCon (Succ (Succ Zero)), TVar (Succ Zero)]) lVec (LKArgsType kBool (LKArgsIdx (KVarT (EThere EHere)) LKArgsNil))) kBool))
                                )
                                ( LTyCoLam
                                    kProS1
                                    (KPro (lookupAlgInd lNat) KArgsNil (LThere LHere) (FieldsOfCons FieldsOfNil) (KFieldsCons (KVarT EHere) KFieldsNil))
                                    (LKArr (KTm TyMatch Refl) KMultMany kBool (LKArr (KTm TyMatch Refl) KMultMany (LKConApp (Is (Succ (Succ (Succ Zero)))) (Is [TCon (Succ (Succ Zero)), TVar (Succ Zero)]) lVec (LKArgsType kBool (LKArgsIdx (KVarT (EThere EHere)) LKArgsNil))) kBool))
                                    ( LTyLam
                                        KMultMany
                                        kBool
                                        ( LTyLam
                                            KMultMany
                                            (LKConApp (Is (Succ (Succ (Succ Zero)))) (Is [TCon (Succ (Succ Zero)), TVar (Succ (Succ Zero))]) lVec (LKArgsType kBool (LKArgsIdx (KVarT (EThere (EThere EHere))) LKArgsNil)))
                                            (LTyVar (EThere EHere) (LLiftedResult kBool))
                                            (fTyTCon (Succ (Succ Zero)))
                                        )
                                        (fTyTArr ModeP (fTyTTm (fEEMatch Unmatchable)) fTyTMultMany (fTyTApp (fTyTApp (fTyTCon (Succ (Succ (Succ Zero)))) (fTyTCon (Succ (Succ Zero)))) (fTyVar (Succ (Succ Zero)) (NeqLt ltZeroSucc))) (fTyTCon (Succ (Succ Zero))))
                                    )
                                )
                            )
                            LAltsNil
                        )
                    )
         in case logicalCanonicalData
                sig
                (Succ (Succ Zero))
                []
                [MkCon [], MkCon []]
                []
                ( ECase
                    TMultMany
                    ( ECon
                        (Succ (Succ (Succ Zero)))
                        (Succ Zero)
                        [TCon (Succ (Succ Zero)), TPro (Succ Zero) (Succ Zero) [] [TPro (Succ Zero) Zero [] []]]
                        [TagTyK, TagCo, TagTm, TagTm]
                        [TPro (Succ Zero) Zero [] []]
                        [RANom (CoRefl (TPro (Succ Zero) (Succ Zero) [] [TPro (Succ Zero) Zero [] []]))]
                        [ECon (Succ (Succ Zero)) Zero [] [] [] [] [], ECon (Succ (Succ (Succ Zero))) Zero [TCon (Succ (Succ Zero)), TPro (Succ Zero) Zero [] []] [TagCo] [] [RANom (CoRefl (TPro (Succ Zero) Zero [] []))] []]
                    )
                    (TCon (Succ (Succ Zero)))
                    [ ECoLam (TPro (Succ Zero) (Succ Zero) [] [TPro (Succ Zero) Zero [] []]) (TPro (Succ Zero) Zero [] []) (EAbsurd (TCon (Succ (Succ Zero))) (CoVar Zero))
                    , ETLam
                        ModeP
                        (KTy (TCon (Succ Zero)))
                        ( ECoLam
                            (TPro (Succ Zero) (Succ Zero) [] [TPro (Succ Zero) Zero [] []])
                            (TPro (Succ Zero) (Succ Zero) [] [TVar Zero])
                            (ELam ModeP TMultMany (TCon (Succ (Succ Zero))) (ELam ModeP TMultMany (tConApp (Succ (Succ (Succ Zero))) [TCon (Succ (Succ Zero)), TVar (Succ (Succ Zero))]) (EVar (Succ Zero))))
                        )
                    ]
                )
                lws
                lBool
                dHead of
                CanonicalData j _ _ _ _ _ _ -> j == n0

-- | Test 5: Vacuous 'ECoLam' over an inconsistent nominal equation @(Z ~ S Z) => Void@ normalizes cleanly.
testVacuousCoLam :: Bool
testVacuousCoLam = case buildLogicalTestSig of
    Nothing -> False
    Just (BuiltTestSig sig Refl lws) ->
        let kVoid :: LogicalKind LogicalTestSig g L0 VoidTy KType
            kVoid = LKConApp (Is Zero) (Is []) lVoid LKArgsNil
            kProZ = KPro (lookupAlgInd lNat) KArgsNil LHere FieldsOfNil KFieldsNil
            kProS1 = KPro (lookupAlgInd lNat) KArgsNil (LThere LHere) (FieldsOfCons FieldsOfNil) (KFieldsCons kProZ KFieldsNil)
            dVac :: LogicalHasType LogicalTestSig [] L0 (ECoLam ProZ (ProS ProZ) (EAbsurd VoidTy (CoVar Zero))) (TCoArr ProZ (ProS ProZ) VoidTy)
            dVac = LTyCoLam kProZ kProS1 kVoid (LTyAbsurd (CVar EHere) (ApartPro (NeqLt ltZeroSucc)) kVoid)
         in case logicalNormalize
                sig
                (ECoLam (TPro (Succ Zero) Zero [] []) (TPro (Succ Zero) (Succ Zero) [] [TPro (Succ Zero) Zero [] []]) (EAbsurd (TCon Zero) (CoVar Zero)))
                (TCoArr (TPro (Succ Zero) Zero [] []) (TPro (Succ Zero) (Succ Zero) [] [TPro (Succ Zero) Zero [] []]) (TCon Zero))
                lws
                dVac of
                NormalizesTo v st _ ->
                    v == ECoLam (TPro n1 n0 [] []) (TPro n1 n1 [] [TPro n1 n0 [] []]) (EAbsurd (TCon n0) (CoVar n0))
                        && stepLen st == n0

-- | Test 6: Acyclic newtype @Age@ wrap + unwrap normalizes in 2 typed steps and 0 erased runtime steps.
testAcyclicNewtypeAge :: Bool
testAcyclicNewtypeAge = case buildLogicalTestSig of
    Nothing -> False
    Just (BuiltTestSig sig Refl lws) ->
        let kNat = LKConApp (Is (Succ Zero)) (Is []) lNat LKArgsNil
            kAge = LKConApp (Is (Succ (Succ (Succ (Succ Zero))))) (Is []) lAge LKArgsNil
            dWrap = LTyCastR (LTyCon lNat LHere LKArgsNil LSlotsNil) (RCSym (RCNew lAge KArgsNil)) kAge
            dUnwrap = LTyCastR dWrap (RCNew lAge KArgsNil) kNat
            okCanon =
                case logicalCanonicalData
                    sig
                    (Succ Zero)
                    []
                    [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]
                    []
                    (ECastR (ECastR (ECon (Succ Zero) Zero [] [] [] [] []) (RCoSym (RCoNew (Succ (Succ (Succ (Succ Zero)))) []))) (RCoNew (Succ (Succ (Succ (Succ Zero)))) []))
                    lws
                    lNat
                    dUnwrap of
                    CanonicalData j _ _ _ _ st _ -> j == n0 && stepLen st == n2
            okRun =
                case logicalNormalizeRuntime
                    sig
                    (ECastR (ECastR (ECon (Succ Zero) Zero [] [] [] [] []) (RCoSym (RCoNew (Succ (Succ (Succ (Succ Zero)))) []))) (RCoNew (Succ (Succ (Succ (Succ Zero)))) []))
                    (TCon (Succ Zero))
                    lws
                    dUnwrap of
                    RNormalizes rv rsteps _ -> rv == RCon n2 n0 [] [] && stepLen rsteps == n0
         in okCanon && okRun

-- | Test 7: Higher-order acyclic newtype @Endo Nat = Nat -> Nat@ wrap, unwrap, and apply to @Z@.
testHigherOrderNewtypeEndo :: Bool
testHigherOrderNewtypeEndo = case buildLogicalTestSig of
    Nothing -> False
    Just (BuiltTestSig sig Refl lws) ->
        let kNat :: LogicalKind LogicalTestSig g L0 NatTy KType
            kNat = LKConApp (Is (Succ Zero)) (Is []) lNat LKArgsNil
            kEndoNat :: LogicalKind LogicalTestSig [] L0 EndoNatTy KType
            kEndoNat = LKConApp (Is (Succ (Succ (Succ (Succ (Succ Zero)))))) (Is [TCon (Succ Zero)]) lEndo (LKArgsType kNat LKArgsNil)
            dSuccLam :: LogicalHasType LogicalTestSig [] L0 (ELam ModeP TMultMany NatTy (SuccE (EVar Zero))) (TArr ModeP Unm TMultMany NatTy NatTy)
            dSuccLam =
                LTyLam
                    KMultMany
                    kNat
                    (LTyCon lNat (LThere LHere) LKArgsNil (LSlotsField (LTyVar EHere (LLiftedResult kNat)) LSlotsNil))
                    (fTyTCon (Succ Zero))
            dWrap = LTyCastR dSuccLam (RCSym (RCNew lEndo (KArgsCons (KCon lNat) KArgsNil))) kEndoNat
            dUnwrap = LTyCastR dWrap (RCNew lEndo (KArgsCons (KCon lNat) KArgsNil)) (LKArr (KTm TyMatch Refl) KMultMany kNat kNat)
            dApp = LTyApp dUnwrap (LTyCon lNat LHere LKArgsNil LSlotsNil)
         in case logicalCanonicalData
                sig
                (Succ Zero)
                []
                [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]
                []
                ( EApp
                    ( ECastR
                        (ECastR (ELam ModeP TMultMany (TCon (Succ Zero)) (ECon (Succ Zero) (Succ Zero) [] [TagTm] [] [] [EVar Zero])) (RCoSym (RCoNew (Succ (Succ (Succ (Succ (Succ Zero))))) [TCon (Succ Zero)])))
                        (RCoNew (Succ (Succ (Succ (Succ (Succ Zero))))) [TCon (Succ Zero)])
                    )
                    (ECon (Succ Zero) Zero [] [] [] [] [])
                )
                lws
                lNat
                dApp of
                CanonicalData j _ _ _ _ _ _ -> j == n1

-- | Test 8: 'ECaseMatch' and 'logicalCanonicalMatch'.
testCaseMatchCanon :: Bool
testCaseMatchCanon = case buildLogicalTestSig of
    Nothing -> False
    Just (BuiltTestSig sig Refl lws) ->
        let dCase = LTyCaseMatch LTyMatch (LLiftedResult LKMatchability) LTyMatch LTyMatch
         in case logicalCanonicalMatch sig (ECaseMatch (EMatch Matchable) TMatchability (EMatch Unmatchable) (EMatch Matchable)) lws dCase of
                CanonicalMatch Unmatchable _ -> True
                CanonicalMatch Matchable _ -> False

-- | Test 9: 'ECaseLit' and 'logicalCanonicalPrim'.
testCaseLitCanon :: Bool
testCaseLitCanon = case buildLogicalTestSig of
    Nothing -> False
    Just (BuiltTestSig sig Refl lws) ->
        let dCase ::
                LogicalHasType
                    LogicalTestSig
                    []
                    L0
                    ( ECaseLit
                        (ELit (LInt (Nonnegative (B1 BZero))))
                        (TPrim PInt)
                        [LInt (Nonnegative BZero), LInt (Nonnegative (B1 BZero))]
                        [ELit (LInt (Nonnegative (B2 BZero))), ELit (LInt (Nonnegative (B1 (B1 BZero))))]
                        (ELit (LInt (Nonnegative BZero)))
                    )
                    (TPrim PInt)
            dCase =
                LTyCaseLit
                    LTyLit
                    LPrimitiveResult
                    Refl
                    (LLBCons LTyLit (LLBCons LTyLit LLBNil))
                    LTyLit
         in case logicalCanonicalPrim
                sig
                PInt
                ( ECaseLit
                    (ELit (LInt (Nonnegative (B1 BZero))))
                    (TPrim PInt)
                    [LInt (Nonnegative BZero), LInt (Nonnegative (B1 BZero))]
                    [ELit (LInt (Nonnegative (B2 BZero))), ELit (LInt (Nonnegative (B1 (B1 BZero))))]
                    (ELit (LInt (Nonnegative BZero)))
                )
                lws
                dCase of
                CanonicalPrim l Refl _ -> l == LInt (Nonnegative (B1 (B1 BZero)))

-- | Test 10: Strict primitive constructor field reduces to bare literal in 'logicalCanonicalData'.
testStrictPrimFieldCon :: Bool
testStrictPrimFieldCon = case buildLogicalTestSig of
    Nothing -> False
    Just (BuiltTestSig sig Refl lws) ->
        let dField =
                LTyApp
                    (LTyLam KMultMany LKMatchability LTyLit (fTyTPrim PInt))
                    LTyMatch
            dCon ::
                LogicalHasType
                    LogicalTestSig
                    []
                    L0
                    (ECon (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero [] [TagPrim] [] [] [EApp (ELam ModeP TMultMany TMatchability (ELit (LInt (Nonnegative (B1 (B1 BZero)))))) (EMatch Matchable)])
                    BoxIntTy
            dCon = LTyCon lBoxInt LHere LKArgsNil (LSlotsPrim dField LSlotsNil)
         in case logicalCanonicalData
                sig
                (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                []
                [MkCon [SPrimField PInt]]
                []
                (ECon (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero [] [TagPrim] [] [] [EApp (ELam ModeP TMultMany TMatchability (ELit (LInt (Nonnegative (B1 (B1 BZero)))))) (EMatch Matchable)])
                lws
                lBoxInt
                dCon of
                CanonicalData j _ _ es _ _ _ -> j == n0 && es == [ELit (LInt (Nonnegative (B1 (B1 BZero))))]

-- | Test 11: Logical consistency + all 3 unconstrained-'HasType' necessity counterexamples.
testConsistencyAndNecessity :: Bool
testConsistencyAndNecessity =
    let okVoidPos = isLogicalSig voidSig
        okNegNewtypeRej = not (isLogicalSig negNewtypeSig)
        okNegDataRej = not (isLogicalSig negDataSig)
        okEfixWitness = derivSize efixInhabitsVoid /= 0
        okNegNewtypeWitness = derivSize negNewtypeInhabitsVoid /= 0
        okNegDataWitness = derivSize negDataInhabitsVoid /= 0
        okConsistentWired = case checkLogicalSig [MkDecl [] []] of
            Nothing -> False
            Just ls ->
                let lws = mkLogicalWfSig [MkDecl [] []] wfVoidSig ls
                    _refute0 :: forall e. Is e -> LogicalHasType VoidSig [] L0 e (TCon Zero) -> Bool
                    _refute0 (Is e) d = logicalConsistent [MkDecl [] []] Zero e lws LHere d
                    _refuteApp :: forall e. Is e -> LogicalHasType VoidSig [] L1 e (tConApp Zero []) -> Bool
                    _refuteApp (Is e) d = logicalConsistentApp [MkDecl [] []] Zero [] [] e lws LHere d
                 in True
     in okVoidPos && okNegNewtypeRej && okNegDataRej && okEfixWitness && okNegNewtypeWitness && okNegDataWitness && okConsistentWired

-- | Runtime test suite for Slice 10a-1 logical soundness.
logicalTests :: List (Tuple2 String Bool)
logicalTests =
    [ ("closed logical Bool observation and retained pointwise case", checkClosedLogicalGround)
    , ("logical positivity accepts Void", isLogicalSig voidSig)
    , ("logical positivity accepts Unit/Bool/Nat/List/Eq/Cmp", isLogicalSig sigPositiveExtra)
    , ("logical positivity accepts rich signature (Vec, Tree, Age, Endo, TagW, AgeBox, BoxInt)", hasLogicalTestSig)
    , ("logical positivity rejects negative datatype Bad = MkBad (Bad -> Void)", not (isLogicalSig negDataSig))
    , ("logical positivity rejects negative recursive newtype Bad = MkBad (Bad -> Void)", not (isLogicalSig negNewtypeSig))
    , ("logical positivity rejects signature with recursive newtype Rec = MkRec (Rec -> Bool)", not (isLogicalSig sigWithRecNewtype))
    , ("logical positivity rejects cyclic newtype Loop = MkLoop Loop", not (isLogicalSig sigCyclicNewtype))
    , ("logical positivity rejects mutually cyclic newtypes A <-> B", not (isLogicalSig sigMutualCyclicNewtype))
    , ("logical positivity rejects double-negative datatype D = MkD ((D -> Void) -> Void)", not (isLogicalSig sigDoubleNegData))
    , ("logical positivity rejects existential KType hiding self", not (isLogicalSig sigExKTypeBad))
    , ("logical positivity rejects type family declaration", not (isLogicalSig sigFamilyDecl))
    , ("logical positivity rejects GADT equation mentioning self", not (isLogicalSig sigSelfEqData))
    , ("logical positivity rejects higher-kinded datatype parameter", not (isLogicalSig sigHigherKindParam))
    , ("logical NbE normalizes Level-1 polymorphic id @Nat Z (typed, erased, call-by-need, canonical, reified)", testPolyIdNorm)
    , ("logical NbE normalizes Level-1 let-polymorphism let id = /\\a.\\x.x in id @Nat (S Z)", testLetPolyNorm)
    , ("logical NbE normalizes Level-0 retained TPi ModeP + ECaseR isZeroR (S Z) -> False", testRetainedCaseRNorm)
    , ("logical NbE normalizes GADT Vec headVec with EAbsurd in VNil branch", testGadtHeadVec)
    , ("logical NbE normalizes vacuous ECoLam over inconsistent equation (Z ~ S Z) => Void", testVacuousCoLam)
    , ("logical NbE normalizes acyclic newtype Age wrap/unwrap (2 typed steps, 0 erased steps)", testAcyclicNewtypeAge)
    , ("logical NbE normalizes higher-order acyclic newtype Endo Nat wrap/unwrap/apply", testHigherOrderNewtypeEndo)
    , ("logical NbE canonicalizes ECaseMatch via logicalCanonicalMatch", testCaseMatchCanon)
    , ("logical NbE canonicalizes ECaseLit via logicalCanonicalPrim", testCaseLitCanon)
    , ("logical NbE reduces strict primitive constructor field to bare literal", testStrictPrimFieldCon)
    , ("logical consistency and all three unconstrained-HasType necessity counterexamples", testConsistencyAndNecessity)
    ]
