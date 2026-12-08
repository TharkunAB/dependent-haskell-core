{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Compile-time controls for nonlinear fields and nested existential scopes.
module DepLexicalNesting (
    finite,
    diverging,
    lazyLoop,
    valueUnderLoop,
    locallyBlocked,
    demandedLoop,
    enterLambda,
    demandInner,
    demandOuter,
    noSharedOuter,
    noLoopObservation,
    noNeutralObservation,
) where

import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Fresh (LetIndexOk (..), fTyTMatchability)
import DHCore.Dep.ScopedSelector.Closing (closeValue)
import DHCore.Dep.ScopedSelector.Nesting
import DHCore.Dep.ScopedSelector.Scope (ClosedR, Scope (..))
import DHCore.Dep.Step (PackedWitness, Step (..), StepsTo, Value)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)

type One = Succ Zero
type Three = Succ (Succ One)
type Flag = TMatchability
type K = KTy Flag
type Schema = TExists ExplicitExists K Flag
type M = EMatch Matchable
type Witness = TTm M
type Result = TArr ModeP (TTm (EMatch Unmatchable)) TMultMany Flag Flag
type Outer = EPack Schema Witness (ELet TMultMany Flag M M)
type Loop = EFix Schema (EVar Zero)
type Inner = EPack Schema (TVar One) (ELet TMultMany Flag (EVar Zero) (EVar Zero))
type Closure = ELam ModeP TMultMany Flag (ECaseMatch (EVar One) Flag (EVar One) (EVar Three))

{- | The inner witness uses the outer witness and its field uses the outer field.
The result lambda captures both fields.
-}
nested :: HasType sig g p Schema -> Nested sig g Result [Inner, p] Closure
nested dp =
    enter
        (Push dp Base)
        ( Scope
            (Is (KTy TMatchability))
            (Is TMatchability)
            ( TyPack
                (KExists (WfKTy KMatchability) KMatchability)
                (KVarT (EThere EHere))
                (TyLet KMultMany KMatchability (TyVar EHere) (TyVar EHere) fTyTMatchability LetIndexMany)
            )
            ( TyLam
                KMultMany
                KMatchability
                ( TyCaseMatch
                    (TyVar (EThere EHere))
                    (LiftedResult KMatchability)
                    (TyVar (EThere EHere))
                    (TyVar (EThere (EThere (EThere EHere))))
                )
                fTyTMatchability
            )
        )

finite :: Nested [] [] Result [Inner, Outer] Closure
finite =
    nested
        ( TyPack
            (KExists (WfKTy KMatchability) KMatchability)
            (KTm TyMatch Refl)
            (TyLet KMultMany KMatchability TyMatch TyMatch fTyTMatchability LetIndexMany)
        )

diverging :: Nested [] [] Result [Inner, Loop] Closure
diverging = nested (TyFix (KExists (WfKTy KMatchability) KMatchability) (TyVar EHere))

type Q = RCon Zero Zero [] []
type P = RLet Q Q
type InnerAt p = RLet p (RVar Zero)
type Runtime p = CloseRTerm (eraseTerm p) (ClosedR Inner Closure)

-- | Returning the lambda does not demand the outer package, even when it diverges.
lazyLoop :: RValue (Runtime Loop)
lazyLoop = RVLam

-- | Application enters the closure. Both copies contain the unchanged inner original.
enterLambda :: RStep (RApp (Runtime Outer) Q) (RCase (InnerAt P) [InnerAt P, P])
enterLambda = RSBeta

-- | Only the occurrence in the case scrutinee consumes its inner let.
demandInner :: RStep (RCase (InnerAt p) [InnerAt p, p]) (RCase p [InnerAt p, p])
demandInner = RSCaseScrut RSLet

-- | A further step of the outer package affects only that demanded occurrence.
demandOuter :: RStep p t -> RStep (RCase p [InnerAt p, p]) (RCase t [InnerAt p, p])
demandOuter = RSCaseScrut

-- | When the concrete outer field steps, the two inactive occurrences cannot advance with it.
noSharedOuter :: RStep (RCase P [InnerAt P, P]) (RCase Q [InnerAt Q, Q]) -> Void
noSharedOuter st = case rStepUnique (demandOuter RSLet) st of {}

-- | No finite trace from this looping expression yields a package witness.
noLoopObservation :: StepsTo sig g (EFix t (EVar Zero)) terminal -> PackedWitness sig g terminal schema w -> Void
noLoopObservation StarRefl obs = case obs of {}
noLoopObservation (StarStep SFix rest) obs = noLoopObservation rest obs

-- | An open neutral cannot supply a package witness.
noNeutralObservation :: StepsTo sig g (EVar n) terminal -> PackedWitness sig g terminal schema w -> Void
noNeutralObservation StarRefl obs = case obs of {}
noNeutralObservation (StarStep st _) _ = case st of {}

-- | Every local value stays a value when the suspended outer package loops.
valueUnderLoop :: foreach (schema :: Ty) (body :: Expr) -> Value sig g body -> RValue (ClosedR (EFix schema (EVar Zero)) body)
valueUnderLoop schema body v = closeValue [EFix schema (EVar Zero)] body v

-- | The private field alone cannot take a local step.
locallyBlocked :: RStep (RVar Zero) b -> Void
locallyBlocked st = case st of {}

-- | Closing that field with the typed loop above introduces an actual runtime step.
demandedLoop :: RStep (ClosedR Loop (EVar Zero)) (RFix (RVar Zero))
demandedLoop = RSFix
