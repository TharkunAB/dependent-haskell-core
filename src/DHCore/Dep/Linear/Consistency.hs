{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Linearity refutations, necessity theorems, and worked positive kernel
witnesses for Slice 9f.

All proofs in this module are total Haskell terms checked directly by GHC.
See Note [Linearity refutations and necessity proofs].
-}
module DHCore.Dep.Linear.Consistency (
    -- * Reference linear signature and constructors
    dUnit (..),
    dBool (..),
    dNat (..),
    dPair (..),
    dUr (..),
    dEmpty (..),
    dTag (..),
    dLVec (..),
    dRegion (..),
    LinTestSig,
    linTestSig (..),
    unitTy (..),
    boolTy (..),
    natTy (..),
    pairTy (..),
    urTy (..),
    emptyTy (..),
    tagTy (..),
    lvecTy (..),
    regionTy (..),
    mkUnitE (..),
    mkTrueE (..),
    mkFalseE (..),
    mkZeroE (..),
    mkSuccE (..),
    mkPairE (..),
    mkUrE (..),
    mkTagE (..),
    mkLVNilE (..),
    mkLVConsE (..),
    mkRegionE (..),

    -- * Counterexample expressions
    dupExpr (..),
    dropExpr (..),
    branchDropExpr (..),
    absurdDupExpr (..),
    absurdUntouchedExpr (..),
    lazyManyAbsurdDropExpr (..),
    linLetTermVarBody (..),
    ForEachLinearExpr,
    forEachLinearExpr (..),
    linAppIdExpr (..),

    -- * Refutation and necessity theorems (total, returning Void)
    dupNotLinear,
    dropNotLinear,
    branchDropNotLinear,
    absurdWithDupNotLinear,
    lazyManyAbsurdDropNotLinear,
    symSubMultBreaksLinearity,
    linLetTermVarRejected,
    spentCannotDerefAgain,

    -- * Closed call-by-need single-use theorem
    SingleUseTrace (..),
    singleUseLinearThunk,

    -- * Worked positive kernel witnesses
    absurdUntouchedLinearOk,
    forEachLinearTermVarOk,
    linIdOk,
    linToManyCoerceOk,
    linSwapOk,
    urDupOk,
    urDropOk,
    lvecConsOk,
    polyAppOk,
    regionUseOk,
) where

import DHCore.Dep.Desc (FreshTm4 (..))
import DHCore.Dep.EraseThm.CallByNeed (NeedCtx (..), NeedCtxReady (..), NeedStep (..), ctxDepth (..), fillNeedCtx (..))
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (RValue (..), eraseTerm (..))
import DHCore.Dep.Fresh (FreshTyView (..), freshTyView, neqIrrefl)
import DHCore.Dep.Linear.CallByNeed
import DHCore.Dep.Linear.Mult
import DHCore.Dep.Linear.Preserve (uScaleZeroEq)
import DHCore.Dep.Linear.Usage
import DHCore.Dep.Sig (Is (..), Lookup (..), lookupUnique)
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)

{- Note [Linearity refutations and necessity proofs]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module collects machine-checked negative controls (proofs that
non-linear terms have no 'UsageOk' derivation at @MOne@, returning 'Void')
and positive witnesses (real derivations for linear idioms and dependent
@foreach (n %1 :: Nat)@ binders):

  1. 'dupNotLinear' and 'dropNotLinear': duplicating or dropping a @MOne@
     argument is uninhabited ('notManyLeOne', 'notZeroLeOne').
  2. 'branchDropNotLinear': consuming a linear variable in only one branch
     of a 'Bool' case produces @uSup uOne UZero = uMany@ and fails @MOne@.
  3. 'absurdWithDupNotLinear' vs 'absurdUntouchedLinearOk': an empty case
     @case e of {}@ allows an untouched linear variable @y@ to be absorbed,
     while @case (sink (MkLPair x x)) of {}@ still charges @MMany@ on @x@.
  4. 'lazyManyAbsurdDropNotLinear': applying an unrestricted discarding
     function to 'EAbsurd' cannot absorb a linear obligation under lazy
     evaluation (@uScale MMany UZero = UZero </= uOne@ and
     @uScale MMany (UMult p) = uMany </= uOne@).
  5. 'symSubMultBreaksLinearity': shows why 'SubMult' must remain
     directional: a hypothetical @SubMult MMany MOne@ would make 'dupExpr'
     type-check at @LArr MOne@.
  6. 'linLetTermVarRejected' vs 'forEachLinearTermVarOk': enforces
     Dependent GHC's @CORE.md@ §3.2 invariant — a linear 'ELet' cannot
     occur in types ('TVar Zero'), while a linear retained lambda
     @foreach (n %1 :: Nat) -> Tag n %1 -> LPair@ is accepted.
  7. 'singleUseLinearThunk' and 'spentCannotDerefAgain': end-to-end
     call-by-need theorem proving that a linear @RLet@ transitions from
     'NULetLive' to 'NULetSpent' on 'NDeref' and can never be demanded
     a second time.
-}

-- ---------------------------------------------------------------------------
-- Reference linear signature (9 datatypes)
-- ---------------------------------------------------------------------------

dUnit, dBool, dNat, dPair, dUr, dEmpty, dTag, dLVec, dRegion :: Nat
dUnit = Zero
dBool = Succ Zero
dNat = Succ (Succ Zero)
dPair = Succ (Succ (Succ Zero))
dUr = Succ (Succ (Succ (Succ Zero)))
dEmpty = Succ (Succ (Succ (Succ (Succ Zero))))
dTag = Succ (Succ (Succ (Succ (Succ (Succ Zero)))))
dLVec = Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
dRegion = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))

{- | Type-level copy of 'linTestSig' for cross-module theorem signatures
without open-evaluation step overhead.
-}
type LinTestSig =
    [ [MkLinCon [] []]
    , [MkLinCon [] [], MkLinCon [] []]
    , [MkLinCon [] [], MkLinCon [TagTm] [MkLinField MOne (LCon (Succ (Succ Zero)))]]
    , [ MkLinCon
            [TagTm, TagTm]
            [MkLinField MOne (LCon (Succ (Succ Zero))), MkLinField MOne (LCon (Succ (Succ Zero)))]
      ]
    , [MkLinCon [TagTm] [MkLinField MMany (LCon (Succ (Succ Zero)))]]
    , []
    , [MkLinCon [TagTm] [MkLinField MOne (LCon (Succ Zero))]]
    , [ MkLinCon [TagCo] []
      , MkLinCon
            [TagTyK, TagCo, TagTm, TagTm]
            [ MkLinField MOne (LCon (Succ (Succ Zero)))
            , MkLinField MOne (LCon (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ]
      ]
    , [MkLinCon [TagTm] [MkLinField MOne (LCon (Succ (Succ Zero)))]]
    ]

{- | Linear datatype signature for consistency proofs and tests:
@Unit@, @Bool@, @Nat@, @LPair@, @Ur@, @Empty@, @Tag@, @LVec@, and @Region@.
-}
linTestSig :: LinSig
linTestSig =
    [ [MkLinCon [] []]
    , [MkLinCon [] [], MkLinCon [] []]
    , [MkLinCon [] [], MkLinCon [TagTm] [MkLinField MOne (LCon (Succ (Succ Zero)))]]
    ,
        [ MkLinCon
            [TagTm, TagTm]
            [MkLinField MOne (LCon (Succ (Succ Zero))), MkLinField MOne (LCon (Succ (Succ Zero)))]
        ]
    , [MkLinCon [TagTm] [MkLinField MMany (LCon (Succ (Succ Zero)))]]
    , []
    , [MkLinCon [TagTm] [MkLinField MOne (LCon (Succ Zero))]]
    ,
        [ MkLinCon [TagCo] []
        , MkLinCon
            [TagTyK, TagCo, TagTm, TagTm]
            [ MkLinField MOne (LCon (Succ (Succ Zero)))
            , MkLinField MOne (LCon (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            ]
        ]
    , [MkLinCon [TagTm] [MkLinField MOne (LCon (Succ (Succ Zero)))]]
    ]

unitTy, boolTy, natTy, pairTy, urTy, emptyTy, tagTy, lvecTy, regionTy :: Ty
unitTy = TCon dUnit
boolTy = TCon dBool
natTy = TCon dNat
pairTy = TCon dPair
urTy = TCon dUr
emptyTy = TCon dEmpty
tagTy = TCon dTag
lvecTy = TCon dLVec
regionTy = TCon dRegion

mkUnitE, mkTrueE, mkFalseE, mkZeroE :: Expr
mkUnitE = ECon dUnit Zero [] [] [] [] []
mkTrueE = ECon dBool Zero [] [] [] [] []
mkFalseE = ECon dBool (Succ Zero) [] [] [] [] []
mkZeroE = ECon dNat Zero [] [] [] [] []

mkSuccE :: Expr -> Expr
mkSuccE n = ECon dNat (Succ Zero) [] (TagTm : []) [] [] (n : [])

mkPairE :: Expr -> Expr -> Expr
mkPairE x y = ECon dPair Zero [] (TagTm : TagTm : []) [] [] (x : y : [])

mkUrE :: Expr -> Expr
mkUrE x = ECon dUr Zero [] (TagTm : []) [] [] (x : [])

mkTagE :: Ty -> Expr -> Expr
mkTagE n b = ECon dTag Zero (n : []) (TagTm : []) [] [] (b : [])

mkLVNilE :: Expr
mkLVNilE = ECon dLVec Zero (natTy : TPro dNat Zero [] [] : []) (TagCo : []) [] (RANom (CoRefl (TPro dNat Zero [] [])) : []) []

mkLVConsE :: Ty -> Expr -> Expr -> Expr
mkLVConsE m x xs =
    ECon
        dLVec
        (Succ Zero)
        (natTy : TPro dNat (Succ Zero) [] (m : []) : [])
        (TagTyK : TagCo : TagTm : TagTm : [])
        (m : [])
        (RANom (CoRefl (TPro dNat (Succ Zero) [] (m : []))) : [])
        (x : xs : [])

mkRegionE :: Expr -> Expr
mkRegionE n = ECon dRegion Zero [] (TagTm : []) [] [] (n : [])

-- ---------------------------------------------------------------------------
-- Counterexample and positive expressions
-- ---------------------------------------------------------------------------

-- | @\x -> MkLPair x x@.
dupExpr :: Expr
dupExpr = ELam ModeP TMultOne natTy (mkPairE (EVar Zero) (EVar Zero))

-- | @\x -> MkUnit@.
dropExpr :: Expr
dropExpr = ELam ModeP TMultOne natTy mkUnitE

-- | @\b x -> case b of { True -> x; False -> Z }@.
branchDropExpr :: Expr
branchDropExpr = ELam ModeP TMultOne boolTy (ELam ModeP TMultOne natTy (ECase TMultOne (EVar (Succ Zero)) natTy (EVar Zero : mkZeroE : [])))

-- | @\x -> case (sink (MkLPair x x)) of {}@ under @sink :: LPair %1 -> Empty@.
absurdDupExpr :: Expr
absurdDupExpr = ELam ModeP TMultOne natTy (ECase TMultOne (EApp (EVar (Succ Zero)) (mkPairE (EVar Zero) (EVar Zero))) natTy [])

-- | @\e y -> case e of {}@.
absurdUntouchedExpr :: Expr
absurdUntouchedExpr = ELam ModeP TMultOne emptyTy (ELam ModeP TMultOne natTy (ECase TMultOne (EVar (Succ Zero)) natTy []))

-- | @\x -> (\_ -> MkUnit) (EAbsurd Nat (CoRefl Nat))@.
lazyManyAbsurdDropExpr :: Expr
lazyManyAbsurdDropExpr = ELam ModeP TMultOne natTy (EApp (ELam ModeP TMultMany natTy mkUnitE) (EAbsurd natTy (CoRefl natTy)))

-- | Body @f \@x@ referencing index 0 in a type argument (disallowed in linear 'ELet').
linLetTermVarBody :: Expr
linLetTermVarBody = ETApp (EVar (Succ Zero)) (TVar Zero)

-- | Type-level copy of 'forEachLinearExpr' for cross-module theorem signatures.
type ForEachLinearExpr =
    ELamR
        ModeP
        Required
        TMultOne
        (TCon (Succ (Succ Zero)))
        ( ELam
            ModeP
            TMultOne
            (TApp (TCon (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (TVar Zero))
            ( ECase
                TMultOne
                (EVar Zero)
                (TCon (Succ (Succ (Succ Zero))))
                [ ELam
                    ModeP
                    TMultOne
                    (TCon (Succ Zero))
                    ( ECase
                        TMultOne
                        (EVar Zero)
                        (TCon (Succ (Succ (Succ Zero))))
                        [ ECon
                            (Succ (Succ (Succ Zero)))
                            Zero
                            []
                            [TagTm, TagTm]
                            []
                            []
                            [EVar (Succ (Succ Zero)), ECon (Succ (Succ Zero)) Zero [] [] [] [] []]
                        , ECon
                            (Succ (Succ (Succ Zero)))
                            Zero
                            []
                            [TagTm, TagTm]
                            []
                            []
                            [ECon (Succ (Succ Zero)) Zero [] [] [] [] [], EVar (Succ (Succ Zero))]
                        ]
                    )
                ]
            )
        )

{- | @foreach (n %1 :: Nat) -> Tag n %1 -> LPair@ consuming both @n@ and @t@ linearly
while mentioning @n@ inside the type @Tag n@ of @t@.
-}
forEachLinearExpr :: Expr
forEachLinearExpr =
    ELamR
        ModeP
        Required
        TMultOne
        natTy
        ( ELam
            ModeP
            TMultOne
            (TApp (TCon dTag) (TVar Zero))
            ( ECase
                TMultOne
                (EVar Zero)
                pairTy
                [ ELam
                    ModeP
                    TMultOne
                    boolTy
                    ( ECase
                        TMultOne
                        (EVar Zero)
                        pairTy
                        [ mkPairE (EVar (Succ (Succ Zero))) mkZeroE
                        , mkPairE mkZeroE (EVar (Succ (Succ Zero)))
                        ]
                    )
                ]
            )
        )

-- | @(\x -> x) Z@ for the end-to-end call-by-need single-use theorem.
linAppIdExpr :: Expr
linAppIdExpr = EApp (ELam ModeP TMultOne natTy (EVar Zero)) mkZeroE

-- ---------------------------------------------------------------------------
-- Signature lookup witnesses for LinTestSig
-- ---------------------------------------------------------------------------

luUnit :: Lookup LinTestSig dUnit [MkLinCon [] []]
luUnit = LHere

luBool :: Lookup LinTestSig dBool [MkLinCon [] [], MkLinCon [] []]
luBool = LThere LHere

luNat :: Lookup LinTestSig dNat [MkLinCon [] [], MkLinCon [TagTm] [MkLinField MOne (LCon dNat)]]
luNat = LThere (LThere LHere)

luPair :: Lookup LinTestSig dPair [MkLinCon [TagTm, TagTm] [MkLinField MOne (LCon dNat), MkLinField MOne (LCon dNat)]]
luPair = LThere (LThere (LThere LHere))

luUr :: Lookup LinTestSig dUr [MkLinCon [TagTm] [MkLinField MMany (LCon dNat)]]
luUr = LThere (LThere (LThere (LThere LHere)))

luEmpty :: Lookup LinTestSig dEmpty []
luEmpty = LThere (LThere (LThere (LThere (LThere LHere))))

luTag :: Lookup LinTestSig dTag [MkLinCon [TagTm] [MkLinField MOne (LCon dBool)]]
luTag = LThere (LThere (LThere (LThere (LThere (LThere LHere)))))

luLVec :: Lookup LinTestSig dLVec [MkLinCon [TagCo] [], MkLinCon [TagTyK, TagCo, TagTm, TagTm] [MkLinField MOne (LCon dNat), MkLinField MOne (LCon dLVec)]]
luLVec = LThere (LThere (LThere (LThere (LThere (LThere (LThere LHere))))))

luRegion :: Lookup LinTestSig dRegion [MkLinCon [TagTm] [MkLinField MOne (LCon dNat)]]
luRegion = LThere (LThere (LThere (LThere (LThere (LThere (LThere (LThere LHere)))))))

-- ---------------------------------------------------------------------------
-- Refutation and necessity theorems
-- ---------------------------------------------------------------------------

-- | Duplicating a linear variable has no 'UsageOk' derivation at @MOne@.
dupNotLinear :: UsageOk LinTestSig [] dupExpr (LArr MOne (LCon dNat) (LCon dPair)) [] -> Void
dupNotLinear (ULam (UCon ld li dfs) subX) = case lookupUnique ld luPair of
    Refl -> case lookupUnique li LHere of
        Refl -> case dfs of
            FUsTm (Is MOne) (UVar _ (Is Zero) LHere) (FUsTm (Is MOne) (UVar _ (Is Zero) LHere) (FUsNil _)) ->
                case subX of
                    SUMult subManyOne -> notManyLeOne subManyOne

-- | Dropping a linear variable has no 'UsageOk' derivation at @MOne@.
dropNotLinear :: UsageOk LinTestSig [] dropExpr (LArr MOne (LCon dNat) (LCon dUnit)) [] -> Void
dropNotLinear (ULam (UCon _ _ (FUsNil _)) subZeroOne) = notZeroLeOne subZeroOne

-- | Dropping a linear variable in one branch of a case has no 'UsageOk' derivation at @MOne@.
branchDropNotLinear ::
    UsageOk LinTestSig [] branchDropExpr (LArr MOne (LCon dBool) (LArr MOne (LCon dNat) (LCon dNat))) [] ->
    Void
branchDropNotLinear
    ( ULam
            ( ULam
                    ( UCase
                            (Is q)
                            _
                            (UVar _ (Is (Succ Zero)) (LThere LHere))
                            (AUsCons (UVar _ (Is Zero) LHere) (AUsOne (UCon _ _ (FUsNil _))))
                        )
                    subX
                )
            _
        ) = case uScaleZeroEq q of
        Refl -> case subX of
            SUMult subManyOne -> notManyLeOne subManyOne

-- | Helper: @uScale p (UMult MMany) == UMult MMany@.
uScaleManyEq :: foreach (p :: Mult) -> uScale p (UMult MMany) :~: UMult MMany
uScaleManyEq MOne = Refl
uScaleManyEq MMany = Refl
uScaleManyEq (MVar _) = Refl
uScaleManyEq (MMul _ _) = Refl

{- | Empty case on a duplicated linear scrutinee is still rejected at @MOne@:
@case (sink (MkLPair x x)) of {}@ charges @MMany@ on @x@ regardless of @AUsEmpty@.
-}
absurdWithDupNotLinear ::
    UsageOk
        LinTestSig
        [LETerm (LArr MOne (LCon dPair) (LCon dEmpty))]
        absurdDupExpr
        (LArr MOne (LCon dNat) (LCon dNat))
        delta ->
    Void
absurdWithDupNotLinear
    ( ULam
            ( UCase
                    (Is q)
                    ldE
                    ( UApp
                            (Is pm)
                            (UVar _ (Is (Succ Zero)) (LThere LHere))
                            (UCon ldP liP dfs)
                        )
                    da
                )
            subX
        ) =
        case lookupUnique ldE luEmpty of
            Refl -> case lookupUnique ldP luPair of
                Refl -> case lookupUnique liP LHere of
                    Refl -> case dfs of
                        FUsTm (Is MOne) (UVar _ (Is Zero) LHere) (FUsTm (Is MOne) (UVar _ (Is Zero) LHere) (FUsNil _)) ->
                            case da of
                                AUsEmpty bfAltCtx slAlt -> case slAlt of
                                    SameLenCons _ _ _ -> case bfAltCtx of
                                        BFCCons _ bfAlt _ ->
                                            case (uScaleManyEq pm, uScaleManyEq q) of
                                                (Refl, Refl) -> case bfAlt of
                                                    BFZero -> case subX of
                                                        SUMult subManyOne -> notManyLeOne subManyOne
                                                    BFMult _ -> case subX of
                                                        SUMult subManyOne -> notManyLeOne subManyOne

-- | Helper: @uScale p (UMult q) == UMult (mMul p q)@.
uScaleMultLocal :: foreach (p :: Mult) (q :: Mult) -> uScale p (UMult q) :~: UMult (mMul p q)
uScaleMultLocal MOne _ = Refl
uScaleMultLocal MMany _ = Refl
uScaleMultLocal (MVar _) _ = Refl
uScaleMultLocal (MMul _ _) _ = Refl

{- | Applying an unrestricted discarding function to 'EAbsurd' cannot absorb a
linear variable @x@ under lazy evaluation.
-}
lazyManyAbsurdDropNotLinear ::
    UsageOk LinTestSig [] lazyManyAbsurdDropExpr (LArr MOne (LCon dNat) (LCon dUnit)) [] ->
    Void
lazyManyAbsurdDropNotLinear (ULam (UApp (Is pm) (ULam (UCon _ _ (FUsNil _)) (SUZeroMany subManyPm)) (UAbsurd bfCtx sl)) subX) =
    case sl of
        SameLenCons _ _ _ -> case bfCtx of
            BFCCons _ bf _ -> case bf of
                BFZero -> case uScaleZeroEq pm of
                    Refl -> notZeroLeOne subX
                BFMult r -> case uScaleMultLocal pm r of
                    Refl -> case subX of
                        SUMult subProdOne -> notManyLeOne (SMTrans pm subManyPm (SMTrans (mMul pm r) (subMultMulL pm r) subProdOne))

{- | Necessity of directional 'SubMult': if symmetry yielded @SubMult MMany MOne@,
then 'dupExpr' would type-check as a linear function @LArr MOne@.
-}
symSubMultBreaksLinearity ::
    SubMult MMany MOne ->
    UsageOk LinTestSig [] dupExpr (LArr MOne (LCon dNat) (LCon dPair)) []
symSubMultBreaksLinearity subManyOne =
    ULam
        ( UCon
            luPair
            LHere
            ( FUsTm
                (Is MOne)
                (UVar (Is [LETerm (LCon dNat)]) (Is Zero) LHere)
                (FUsTm (Is MOne) (UVar (Is [LETerm (LCon dNat)]) (Is Zero) LHere) (FUsNil (Is [LETerm (LCon dNat)])))
            )
        )
        (SUMult subManyOne)

{- | @CORE.md@ §3.2 refutation: a linear 'ELet' binder (@MOne@) cannot appear as
@TVar Zero@ in a type argument inside its body.
-}
linLetTermVarRejected :: LetTermVarOk MOne linLetTermVarBody -> Void
linLetTermVarRejected (LTVMany subManyOne) = notManyLeOne subManyOne
linLetTermVarRejected (LTVUnused (TUTApp _ fr)) = case freshTyView fr of
    FreshTyView _ (FrVar4 neq) -> neqIrrefl neq

{- | Single-use refutation: a spent linear @RLet@ frame can never be dereferenced
or forced at any demanded 'NeedCtx'.
-}
spentCannotDerefAgain ::
    foreach (q :: NeedCtx) ->
    NeedCtxReady q ->
    NeedUsageOk lsig (LETerm a : env) (fillNeedCtx q (RVar (ctxDepth q))) r (d0 : db) ->
    SubUsage d0 UZero ->
    Void
spentCannotDerefAgain = spentNotDemanded

-- ---------------------------------------------------------------------------
-- Closed end-to-end call-by-need single-use theorem
-- ---------------------------------------------------------------------------

-- | Compact single-datatype @Nat@ signature for retained @foreach@ erasure proofs at @-O2@.
natSingleSig :: LinSig
natSingleSig = (MkLinCon [] [] : MkLinCon (TagTm : []) (MkLinField MOne (LCon Zero) : []) : []) : []

-- | @(\x -> x) Z@ over 'natSingleSig'.
natAppIdExpr :: Expr
natAppIdExpr = EApp (ELam ModeP TMultOne (TCon Zero) (EVar Zero)) (ECon Zero Zero [] [] [] [] [])

{- | Witness that @(\x %1 -> x) Z@ erases to 'NeedUsageOk', allocates a live
linear @RLet@ on 'NBeta', transitions to 'NULetSpent' on 'NDeref', and
proves that no further 'NDeref' or 'NForce' can demand the spent binding.
-}
data SingleUseTrace where
    SingleUseTrace ::
        NeedUsageOk
            (eraseLinSig natSingleSig)
            []
            (RLet (RCon (Succ Zero) Zero [] []) (RCon (Succ Zero) Zero [] []))
            (LCon (Succ Zero))
            [] ->
        ( forall r.
          foreach (q :: NeedCtx) ->
          NeedCtxReady q ->
          NeedUsageOk
            (eraseLinSig natSingleSig)
            [LETerm (LCon (Succ Zero))]
            (fillNeedCtx q (RVar (ctxDepth q)))
            r
            [UZero] ->
          Void
        ) ->
        SingleUseTrace

{- | End-to-end proof combining 'eraseUsageOk', 'needUsagePreserve' ('NBeta' and
'NDeref'), and 'spentNotDemanded' on @(\x %1 -> x) Z@.
-}
singleUseLinearThunk :: SingleUseTrace
singleUseLinearThunk =
    let natIdOk :: UsageOk natSingleSig [] (ELam ModeP TMultOne (TCon Zero) (EVar Zero)) (LArr MOne (LCon Zero) (LCon Zero)) []
        natIdOk = ULam (UVar (Is [LETerm (LCon Zero)]) (Is Zero) LHere) (SUMult SMRefl)
        srcOk :: UsageOk natSingleSig [] natAppIdExpr (LCon Zero) []
        srcOk = UApp (Is MOne) natIdOk (UCon LHere LHere (FUsNil (Is [])))
     in case eraseUsageOk natSingleSig natAppIdExpr srcOk of
            EraseUsageResult _ dErased SCNil ->
                case needUsagePreserve (eraseTerm natAppIdExpr) dErased NBeta of
                    NeedStepResult _ dLet SCNil ->
                        let stepDeref ::
                                NeedStep
                                    (RLet (RCon (Succ Zero) Zero [] []) (RVar Zero))
                                    (RLet (RCon (Succ Zero) Zero [] []) (RCon (Succ Zero) Zero [] []))
                            stepDeref = NDeref (Is NCHole) (RVCon ReadyEnd) NCRHole
                         in case needUsagePreserve (RLet (RCon (Succ Zero) Zero [] []) (RVar Zero)) dLet stepDeref of
                                NeedStepResult _ dSpent SCNil ->
                                    SingleUseTrace dSpent (\q rdy dBody -> spentNotDemanded q rdy dBody SUZero)

-- ---------------------------------------------------------------------------
-- Worked positive kernel witnesses
-- ---------------------------------------------------------------------------

-- | Empty case absorbs an untouched linear variable @y@: @\e %1 y %1 -> case e of {}@.
absurdUntouchedLinearOk ::
    UsageOk LinTestSig [] absurdUntouchedExpr (LArr MOne (LCon dEmpty) (LArr MOne (LCon dNat) (LCon dNat))) []
absurdUntouchedLinearOk =
    ULam
        ( ULam
            ( UCase
                (Is MOne)
                luEmpty
                (UVar (Is [LETerm (LCon dNat), LETerm (LCon dEmpty)]) (Is (Succ Zero)) (LThere LHere))
                ( AUsEmpty
                    (BFCCons (UMult MOne) (BFMult MOne) (BFCCons UZero BFZero BFCNil))
                    (SameLenCons (LETerm (LCon dNat)) (UMult MOne) (SameLenCons (LETerm (LCon dEmpty)) UZero SameLenNil))
                )
            )
            (SUMult SMRefl)
        )
        (SUMult SMRefl)

{- | Dependent linear retained lambda @foreach (n %1 :: Nat) -> Tag n %1 -> LPair@:
@n@ occurs in @Tag n@ and is consumed linearly in both branches of @Bool@.
-}
forEachLinearTermVarOk ::
    UsageOk LinTestSig [] ForEachLinearExpr (LArr MOne (LCon dNat) (LArr MOne (LCon dTag) (LCon dPair))) []
forEachLinearTermVarOk =
    let armT =
            UCon
                luPair
                LHere
                ( FUsTm
                    (Is MOne)
                    (UVar (Is [LETerm (LCon dBool), LETerm (LCon dTag), LETerm (LCon dNat)]) (Is (Succ (Succ Zero))) (LThere (LThere LHere)))
                    ( FUsTm
                        (Is MOne)
                        (UCon luNat LHere (FUsNil (Is [LETerm (LCon dBool), LETerm (LCon dTag), LETerm (LCon dNat)])))
                        (FUsNil (Is [LETerm (LCon dBool), LETerm (LCon dTag), LETerm (LCon dNat)]))
                    )
                )
        armF =
            UCon
                luPair
                LHere
                ( FUsTm
                    (Is MOne)
                    (UCon luNat LHere (FUsNil (Is [LETerm (LCon dBool), LETerm (LCon dTag), LETerm (LCon dNat)])))
                    ( FUsTm
                        (Is MOne)
                        (UVar (Is [LETerm (LCon dBool), LETerm (LCon dTag), LETerm (LCon dNat)]) (Is (Succ (Succ Zero))) (LThere (LThere LHere)))
                        (FUsNil (Is [LETerm (LCon dBool), LETerm (LCon dTag), LETerm (LCon dNat)]))
                    )
                )
        innerCase = UCase (Is MOne) luBool (UVar (Is [LETerm (LCon dBool), LETerm (LCon dTag), LETerm (LCon dNat)]) (Is Zero) LHere) (AUsCons armT (AUsOne armF))
        tagAlt = ULam innerCase (SUMult SMRefl)
        outerCase = UCase (Is MOne) luTag (UVar (Is [LETerm (LCon dTag), LETerm (LCon dNat)]) (Is Zero) LHere) (AUsOne tagAlt)
     in ULamR (ULam outerCase (SUMult SMRefl)) (SUMult SMRefl)

-- | Linear identity @\x %1 -> x@.
linIdOk :: UsageOk LinTestSig [] (ELam ModeP TMultOne natTy (EVar Zero)) (LArr MOne (LCon dNat) (LCon dNat)) []
linIdOk = ULam (UVar (Is [LETerm (LCon dNat)]) (Is Zero) LHere) (SUMult SMRefl)

-- | One-way sub-multiplicity cast weakening @\x %1 -> x@ from @MOne@ to @MMany@.
linToManyCoerceOk ::
    UsageOk
        LinTestSig
        []
        (ESubMult (ELam ModeP TMultOne natTy (EVar Zero)) (SMCoOne ModeP unmatchableTy TMultMany natTy natTy))
        (LArr MMany (LCon dNat) (LCon dNat))
        []
linToManyCoerceOk = USubMult (SLTCOne SMOne) linIdOk

-- | Linear pair swap @\p %1 -> case p of MkLPair x y -> MkLPair y x@.
linSwapOk ::
    UsageOk
        LinTestSig
        []
        (ELam ModeP TMultOne pairTy (ECase TMultOne (EVar Zero) pairTy [ELam ModeP TMultOne natTy (ELam ModeP TMultOne natTy (mkPairE (EVar Zero) (EVar (Succ Zero))))]))
        (LArr MOne (LCon dPair) (LCon dPair))
        []
linSwapOk =
    let body =
            UCon
                luPair
                LHere
                ( FUsTm
                    (Is MOne)
                    (UVar (Is [LETerm (LCon dNat), LETerm (LCon dNat), LETerm (LCon dPair)]) (Is Zero) LHere)
                    ( FUsTm
                        (Is MOne)
                        (UVar (Is [LETerm (LCon dNat), LETerm (LCon dNat), LETerm (LCon dPair)]) (Is (Succ Zero)) (LThere LHere))
                        (FUsNil (Is [LETerm (LCon dNat), LETerm (LCon dNat), LETerm (LCon dPair)]))
                    )
                )
     in ULam (UCase (Is MOne) luPair (UVar (Is [LETerm (LCon dPair)]) (Is Zero) LHere) (AUsOne (ULam (ULam body (SUMult SMRefl)) (SUMult SMRefl)))) (SUMult SMRefl)

-- | Duplicating an unrestricted payload unpacked from a linear @Ur@.
urDupOk ::
    UsageOk
        LinTestSig
        []
        (ELam ModeP TMultOne urTy (ECase TMultOne (EVar Zero) pairTy [ELam ModeP TMultMany natTy (mkPairE (EVar Zero) (EVar Zero))]))
        (LArr MOne (LCon dUr) (LCon dPair))
        []
urDupOk =
    let body =
            UCon
                luPair
                LHere
                ( FUsTm
                    (Is MOne)
                    (UVar (Is [LETerm (LCon dNat), LETerm (LCon dUr)]) (Is Zero) LHere)
                    ( FUsTm
                        (Is MOne)
                        (UVar (Is [LETerm (LCon dNat), LETerm (LCon dUr)]) (Is Zero) LHere)
                        (FUsNil (Is [LETerm (LCon dNat), LETerm (LCon dUr)]))
                    )
                )
     in ULam (UCase (Is MOne) luUr (UVar (Is [LETerm (LCon dUr)]) (Is Zero) LHere) (AUsOne (ULam body (SUMult SMRefl)))) (SUMult SMRefl)

-- | Dropping an unrestricted payload unpacked from a linear @Ur@.
urDropOk ::
    UsageOk
        LinTestSig
        []
        (ELam ModeP TMultOne urTy (ECase TMultOne (EVar Zero) unitTy [ELam ModeP TMultMany natTy mkUnitE]))
        (LArr MOne (LCon dUr) (LCon dUnit))
        []
urDropOk =
    let body = UCon luUnit LHere (FUsNil (Is [LETerm (LCon dNat), LETerm (LCon dUr)]))
     in ULam (UCase (Is MOne) luUr (UVar (Is [LETerm (LCon dUr)]) (Is Zero) LHere) (AUsOne (ULam body subUsageZeroMany))) (SUMult SMRefl)

-- | Linear indexed vector constructor @\x %1 xs %1 -> LVCons x xs@.
lvecConsOk ::
    UsageOk
        LinTestSig
        []
        (ELam ModeP TMultOne natTy (ELam ModeP TMultOne lvecTy (mkLVConsE (TPro dNat Zero [] []) (EVar (Succ Zero)) (EVar Zero))))
        (LArr MOne (LCon dNat) (LArr MOne (LCon dLVec) (LCon dLVec)))
        []
lvecConsOk =
    let conD =
            UCon
                luLVec
                (LThere LHere)
                ( FUsTyK
                    ( FUsCo
                        ( FUsTm
                            (Is MOne)
                            (UVar (Is [LETerm (LCon dLVec), LETerm (LCon dNat)]) (Is (Succ Zero)) (LThere LHere))
                            (FUsTm (Is MOne) (UVar (Is [LETerm (LCon dLVec), LETerm (LCon dNat)]) (Is Zero) LHere) (FUsNil (Is [LETerm (LCon dLVec), LETerm (LCon dNat)])))
                        )
                    )
                )
     in ULam (ULam conD (SUMult SMRefl)) (SUMult SMRefl)

-- | Multiplicity-polymorphic application @\f %1 x %m -> f x@ at @MVar Zero@.
polyAppOk ::
    UsageOk
        LinTestSig
        []
        (ELam ModeP TMultOne (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) natTy natTy) (ELam ModeP (TVar Zero) natTy (EApp (EVar (Succ Zero)) (EVar Zero))))
        (LArr MOne (LArr (MVar Zero) (LCon dNat) (LCon dNat)) (LArr (MVar Zero) (LCon dNat) (LCon dNat)))
        []
polyAppOk =
    let appD =
            UApp
                (Is (MVar Zero))
                (UVar (Is [LETerm (LCon dNat), LETerm (LArr (MVar Zero) (LCon dNat) (LCon dNat))]) (Is (Succ Zero)) (LThere LHere))
                (UVar (Is [LETerm (LCon dNat), LETerm (LArr (MVar Zero) (LCon dNat) (LCon dNat))]) (Is Zero) LHere)
     in ULam (ULam appD (SUMult SMRefl)) (SUMult SMRefl)

-- | Linear resource handle consumer @\r %1 -> case r of MkRegion n -> n@.
regionUseOk ::
    UsageOk
        LinTestSig
        []
        (ELam ModeP TMultOne regionTy (ECase TMultOne (EVar Zero) natTy [ELam ModeP TMultOne natTy (EVar Zero)]))
        (LArr MOne (LCon dRegion) (LCon dNat))
        []
regionUseOk =
    ULam
        (UCase (Is MOne) luRegion (UVar (Is [LETerm (LCon dRegion)]) (Is Zero) LHere) (AUsOne (ULam (UVar (Is [LETerm (LCon dNat), LETerm (LCon dRegion)]) (Is Zero) LHere) (SUMult SMRefl))))
        (SUMult SMRefl)
