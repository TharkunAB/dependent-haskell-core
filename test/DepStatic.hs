{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Compile-time tests for the second kernel: typing derivations,
representational coercions, reduction traces, and type-erasure simulations
checked directly by GHC while compiling this module.
-}
module DepStatic (
    AgeSig,
    depDerivId (..),
    depDerivWrapAge (..),
    depDerivUnwrapAge (..),
    depTraceUnwrapAge (..),
    depErasedUnwrapAge (..),
    depTraceIdApp (..),
    depErasedIdApp (..),
) where

import DHCore.Dep.Ends (rcoRight (..))
import DHCore.Dep.EraseThm (RStep (..), RStepsTo (..), eraseTerm (..))
import DHCore.Dep.Fresh (FreshTy (..), Neq (..))
import DHCore.Dep.Step (CastRValue (..), Step (..), StepsTo (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), RCo (..), SlotTag (..), Ty (..), lowerTy (..))
import DHCore.Dep.Typing
import DHCore.Typing (Lt (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | A signature with @data Nat = Z | S Nat@ (0) and @newtype Age = MkAge Nat@ (1).
type AgeSig =
    [ MkDecl [] [MkCon [], MkCon [SField (TCon Zero [])]]
    , MkNewDecl [] (TCon Zero [])
    ]

-- | @/\(a :: Type). \(x :: a). x@ has type @forall (a :: Type). a -> a@.
depDerivId ::
    HasType
        sig
        []
        (ETLam KType (ELam (TVar Zero) (EVar Zero)))
        (TAll KType (TArr (TVar Zero) (TVar Zero)))
depDerivId =
    TyTLam
        WfKType
        ( TyLam
            (KVarT EHere)
            (TyVar EHere :: HasType sig [ETerm (TVar Zero), EType KType] (EVar Zero) (TVar (Succ Zero)))
            (FTyVar (NeqGt LtZero))
        )

-- | @MkAge Z :: Age@ via representational cast with symmetric newtype axiom.
depDerivWrapAge ::
    HasType
        AgeSig
        []
        (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) [])))
        (TCon (Succ Zero) [])
depDerivWrapAge =
    TyCastR
        (TyCon Here Here KArgsNil SlotsNil)
        (RCSym (RCNew (There Here) KArgsNil))
        (KNew (There Here) KArgsNil)

-- | @unAge (MkAge Z) :: Nat@.
depDerivUnwrapAge ::
    HasType
        AgeSig
        []
        (ECastR (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) []))) (RCoNew (Succ Zero) []))
        (TCon Zero [])
depDerivUnwrapAge =
    TyCastR
        depDerivWrapAge
        (RCNew (There Here) KArgsNil)
        (KCon Here KArgsNil)

{- | @unAge (MkAge Z)@ reduces in two typed steps ('SCastRTrans' then
'SPushRCon') to @Z@.
-}
depTraceUnwrapAge ::
    StepsTo
        AgeSig
        (ECastR (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) []))) (RCoNew (Succ Zero) []))
        (ECon Zero Zero [] [] [] [] [])
depTraceUnwrapAge =
    StepsCons
        (SCastRTrans (CRVNew (NeqGt LtZero :: Neq Zero (Succ Zero)) (Refl :: rcoRight AgeSig (RCoSym (RCoNew (Succ Zero) [])) :~: Just (TCon (Succ Zero) []))))
        (StepsCons (SPushRCon Refl) StepsRefl)

{- | After type erasure, @unAge (MkAge Z)@ and @Z@ are already equal,
requiring zero runtime steps.
-}
depErasedUnwrapAge ::
    RStepsTo
        (eraseTerm (ECastR (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) []))) (RCoNew (Succ Zero) [])))
        (eraseTerm (ECon Zero Zero [] [] [] [] []))
depErasedUnwrapAge = RStepsRefl

-- | @(/\a. \(x :: a). x) \@Nat Z@ reduces to @Z@ in two steps ('STBeta' then 'SBeta').
depTraceIdApp ::
    StepsTo
        AgeSig
        (EApp (ETApp (ETLam KType (ELam (TVar Zero) (EVar Zero))) (TCon Zero [])) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
depTraceIdApp = StepsCons (SAppL STBeta) (StepsCons SBeta StepsRefl)

-- | The erased reduction of @(/\a. \(x :: a). x) \@Nat Z@ takes 'RSUnbox' then 'RSBeta'.
depErasedIdApp ::
    RStepsTo
        (eraseTerm (EApp (ETApp (ETLam KType (ELam (TVar Zero) (EVar Zero))) (TCon Zero [])) (ECon Zero Zero [] [] [] [] [])))
        (eraseTerm (ECon Zero Zero [] [] [] [] []))
depErasedIdApp = RStepsCons (RSAppL RSUnbox) (RStepsCons RSBeta RStepsRefl)
