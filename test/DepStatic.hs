{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Compile-time tests for the second kernel: typing derivations,
representational coercions, reduction traces, and type-erasure simulations
checked directly by GHC while compiling this module.
-}
module DepStatic (
    AgeSig,
    ageSig (..),
    depDerivId (..),
    depDerivWrapAge (..),
    depDerivUnwrapAge (..),
    depTraceUnwrapAge (..),
    depErasedUnwrapAge (..),
    depTraceIdApp (..),
    depErasedIdApp (..),
    depReflectIdApp (..),
    depDerivRCoPiD (..),
    depDerivCoPiDom (..),
    depDerivCoGRefl (..),
    depDerivRCoExists (..),
    tmSlotSig (..),
    wfTmSlotSig (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Ends (conEndOf (..), rcoRight (..))
import DHCore.Dep.EraseThm (RStep (..), RStepsTo, ReflectSteps, eraseTerm (..), reflectSteps)
import DHCore.Dep.Fresh (FreshTy (..), Neq (..))
import DHCore.Dep.Scoped (ScopedE (..), ScopedK (..), ScopedTy (..))
import DHCore.Dep.Step (CastRValue (..), Star (..), Step (..), StepsTo)
import DHCore.Dep.Syntax (Co (..), ConSpine (..), ExistsFlag (..), Expr (..), Kind (..), RCo (..), Ty (..), lowerTy (..), MatchFlag (..))
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (ltZeroSucc)
import Data.Type.Equality ((:~:) (Refl))

-- | A signature with @data Nat = Z | S Nat@ (0) and @newtype Age = MkAge Nat@ (1).
type AgeSig =
    [ MkDecl [] [MkCon [], MkCon [SField (TCon Zero)]]
    , MkNewDecl [] (TCon Zero)
    ]

-- | Value-level copy of 'AgeSig' for retained compile-time theorem calls.
ageSig :: Sig
ageSig =
    MkDecl [] (MkCon [] : MkCon (SField (TCon Zero) : []) : [])
        : MkNewDecl [] (TCon Zero)
        : []

-- | @/\(a :: Type). \(x :: a). x@ has type @forall (a :: Type). a -> a@.
depDerivId ::
    HasType
        sig
        []
        (ETLam KType (ELam (TVar Zero) (EVar Zero)))
        (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))
depDerivId =
    TyTLam
        WfKType
        ( TyLam
            (KVarT EHere)
            (TyVar EHere :: HasType sig [ETerm (TVar Zero), EType KType] (EVar Zero) (TVar (Succ Zero)))
            (FTyVar (NeqLt ltZeroSucc))
        )

-- | @MkAge Z :: Age@ via representational cast with symmetric newtype axiom.
depDerivWrapAge ::
    HasType
        AgeSig
        []
        (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) [])))
        (TCon (Succ Zero))
depDerivWrapAge =
    TyCastR
        (TyCon LHere LHere KArgsNil SlotsNil)
        (RCSym (RCNew (LThere LHere) KArgsNil))
        (KCon (LThere LHere))

-- | @unAge (MkAge Z) :: Nat@.
depDerivUnwrapAge ::
    HasType
        AgeSig
        []
        (ECastR (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) []))) (RCoNew (Succ Zero) []))
        (TCon Zero)
depDerivUnwrapAge =
    TyCastR
        depDerivWrapAge
        (RCNew (LThere LHere) KArgsNil)
        (KCon LHere)

{- | @unAge (MkAge Z)@ reduces in two typed steps ('SCastRTrans' then
'SPushRCon') to @Z@.
-}
depTraceUnwrapAge ::
    StepsTo
        AgeSig
        (ECastR (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) []))) (RCoNew (Succ Zero) []))
        (ECon Zero Zero [] [] [] [] [])
depTraceUnwrapAge =
    StarStep
        (SCastRTrans (CRVNew (NeqLt ltZeroSucc :: Neq Zero (Succ Zero)) (Refl :: conEndOf (rcoRight AgeSig (RCoSym (RCoNew (Succ Zero) []))) :~: IsConSpine (Succ Zero) [])))
        (StarStep (SPushRCon Refl) StarRefl)

{- | After type erasure, @unAge (MkAge Z)@ and @Z@ are already equal,
requiring zero runtime steps.
-}
depErasedUnwrapAge ::
    RStepsTo
        (eraseTerm (ECastR (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) []))) (RCoNew (Succ Zero) [])))
        (eraseTerm (ECon Zero Zero [] [] [] [] []))
depErasedUnwrapAge = StarRefl

-- | @(/\a. \(x :: a). x) \@Nat Z@ reduces to @Z@ in two steps ('STBeta' then 'SBeta').
depTraceIdApp ::
    StepsTo
        AgeSig
        (EApp (ETApp (ETLam KType (ELam (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
depTraceIdApp = StarStep (SAppL STBeta) (StarStep SBeta StarRefl)

-- | The erased reduction of @(/\a. \(x :: a). x) \@Nat Z@ takes 'RSUnbox' then 'RSBeta'.
depErasedIdApp ::
    RStepsTo
        (eraseTerm (EApp (ETApp (ETLam KType (ELam (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] [])))
        (eraseTerm (ECon Zero Zero [] [] [] [] []))
depErasedIdApp = StarStep (RSAppL RSUnbox) (StarStep RSBeta StarRefl)

-- | Well-formedness derivation for 'ageSig'.
wfAgeSig :: WfSig ageSig
wfAgeSig =
    WfDeclsCons
        WfKindsNil
        ( WfConsCons
            (WfCon WfSlotsNil)
            (WfConsCons (WfCon (WfSlotsField (KCon LHere) STyTCon WfSlotsNil)) WfConsNil)
        )
        (WfDeclsNew (WfNew WfKindsNil (KCon LHere) STyTCon) WfDeclsNil)

-- | Converse erasure simulation ('reflectSteps') on @(/\a. \(x :: a). x) \@Nat Z@ checked at compile time.
depReflectIdApp ::
    ReflectSteps
        ageSig
        (EApp (ETApp (ETLam KType (ELam (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (eraseTerm (ECon Zero Zero [] [] [] [] []))
depReflectIdApp =
    reflectSteps
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam KType (ELam (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon LHere LHere KArgsNil SlotsNil))
        depErasedIdApp

-- | Non-reflexive representational 'RCoPiD' coercion @TPi Age Age ~R TPi Nat Nat@ checked at compile time.
depDerivRCoPiD ::
    RCoHas
        AgeSig
        []
        (RCoPiD (RCoNew (Succ Zero) []) (RCoNew (Succ Zero) []))
        (TPi (TCon (Succ Zero)) (TCon (Succ Zero)))
        (TPi (TCon Zero) (TCon Zero))
depDerivRCoPiD =
    RCPiD
        (RCNew (LThere LHere) KArgsNil)
        (KCon (LThere LHere))
        (RCNew (LThere LHere) KArgsNil)

-- | Lift @Age ~R Nat@ under the witness binder of an explicit existential.
depDerivRCoExists ::
    RCoHas
        AgeSig
        []
        (RCoExists ExplicitExists (RCoAll (TTm (EMatch Unmatchable)) KType (RCoNew (Succ Zero) [])))
        (TExists ExplicitExists KType (TCon (Succ Zero)))
        (TExists ExplicitExists KType (TCon Zero))
depDerivRCoExists =
    RCExists
        (RCAll (KTm TyMatch Refl) WfKType (RCNew (LThere LHere) KArgsNil))
        (KAll (KTm TyMatch Refl) WfKType (KCon (LThere LHere)))
        (KAll (KTm TyMatch Refl) WfKType (KCon LHere))

-- | Nominal domain decomposition 'CoPiDom' checked at compile time.
depDerivCoPiDom ::
    CoHas
        AgeSig
        []
        (CoPiDom (CoPiD (CoRefl (TCon Zero)) (CoRefl (TCon Zero))))
        (TCon Zero)
        (TCon Zero)
depDerivCoPiDom = CPiDom (CPiD CRefl (KCon LHere) CRefl)

-- | Heterogeneous nominal coherence coercion 'CoGRefl' checked at compile time.
depDerivCoGRefl ::
    CoHas
        AgeSig
        []
        (CoGRefl (TPro Zero Zero [] []) (CoRefl (TCon Zero)))
        (TPro Zero Zero [] [])
        (TTm (ECast (ECon Zero Zero [] [] [] [] []) (CoRefl (TCon Zero))))
depDerivCoGRefl = CGRefl (KPro LHere KArgsNil LHere FieldsOfNil KFieldsNil) CRefl

{- | A signature with @Nat@ (0), @Tag (n :: Nat) = MkTag Nat@ (1), and
@TmBox (n :: Nat) = MkTmBox (Tag ((\x -> x) n))@ (2), containing a 'TTm'
expression referencing parameter @n@ inside a constructor field slot (slice 8c).
-}
tmSlotSig :: Sig
tmSlotSig =
    MkDecl [] (MkCon [] : MkCon (SField (TCon Zero) : []) : [])
        : MkDecl (KTy (TCon Zero) : []) (MkCon (SField (TCon Zero) : []) : [])
        : MkDecl
            (KTy (TCon Zero) : [])
            (MkCon (SField (TApp (TCon (Succ Zero)) (TTm (EApp (ELam (TCon Zero) (EVar Zero)) (EVar Zero)))) : []) : [])
        : []

-- | Compile-time well-formedness derivation for 'tmSlotSig' (slice 8c).
wfTmSlotSig :: WfSig tmSlotSig
wfTmSlotSig =
    WfDeclsCons
        WfKindsNil
        ( WfConsCons
            (WfCon WfSlotsNil)
            (WfConsCons (WfCon (WfSlotsField (KCon LHere) STyTCon WfSlotsNil)) WfConsNil)
        )
        ( WfDeclsCons
            (WfKindsCons (WfKTy (KCon LHere)) (SKKTy STyTCon) WfKindsNil)
            (WfConsCons (WfCon (WfSlotsField (KCon LHere) STyTCon WfSlotsNil)) WfConsNil)
            ( WfDeclsCons
                (WfKindsCons (WfKTy (KCon LHere)) (SKKTy STyTCon) WfKindsNil)
                ( WfConsCons
                    ( WfCon
                        ( WfSlotsField
                            ( KApp
                                (KCon (LThere LHere))
                                ( KTm
                                    ( TyApp
                                        (TyLam (KCon LHere) (TyVar EHere) FTyTCon)
                                        (TyVarTR EHere)
                                    )
                                    Refl
                                )
                                TRKType
                            )
                            (STyTApp STyTCon (STyTTm (SEEApp (SEELam STyTCon (SEVar (LESucc LEZero))) (SEVar (LESucc LEZero)))))
                            WfSlotsNil
                        )
                    )
                    WfConsNil
                )
                WfDeclsNil
            )
        )
