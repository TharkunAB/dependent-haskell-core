{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Girard's paradox, core]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module proves the core of Hurkens' simplification of Girard's paradox.
Take a type @u@ and two functions @tau :: Set (Set u) -> u@ and
@sigma :: u -> Set (Set u)@, where @Set a = a -> Type@ and membership
@s in S@ is the application @S s@. Assume the law @St@:

  @s in sigma (tau S)  <->  {x | tau (sigma x) in s} in S@.

Then 'girardCore' gives 'Void'. The proof follows mathlib,
@Counterexamples/Girard.lean@ (@Counterexample.girard@), after Hurkens,
"A simplification of Girard's paradox", TLCA 1995.

In the paradox, @u = pi F@ for @F X = (Set (Set X) -> X) -> Set (Set X)@, with
@tau T = lam (G T)@ and @sigma S = app S U tau@. The law @St@ then follows
from @beta@. Hence a @pi@ over @Type -> Type@ that lives in @Type@ with
@lam@, @app@ and @beta@ is inconsistent. This is why the logical fragment is
stratified. See Note [Universe stratification and Godel's incompleteness
boundary] in "DHCore.Dep.Logical.Typing".

This module does not build @pi@, @lam@, @app@ and @beta@. The compiler blocks
the instantiation (see FINDINGS.md): the type former @F@ cannot be a term
argument of a retained @pp@ (a family is not a term, and an arrow type is not
an expression), @foreach@ is not allowed inside the argument type of a family,
and a type application of a function variable is not allowed inside a type.

Design choices. @Omega@ and @Delta@ hold their @forall@ in a data type
(@OmegaD@, @DeltaD@), because a closed family cannot have a polymorphic
right-hand side. A closed family with a @%U@ kind wraps each data type, so
that it can be an argument of @tau@ and @sigma@. The law @St@ uses 'Iff'
(extensional), not equality. A hypothesis of this weaker form makes the
theorem stronger.
-}

module DHCore.Dep.Logical.Girard (
    Iff (..),
    Set,
    Pre,
    Omega,
    Delta,
    Bad,
    St,
    girardCore (..),
) where

import Data.Kind (Type)
import Data.Type.Equality.Dependent (U)
import Data.Void (Void)

-- | Logical equivalence of two propositions (types).
data Iff a b = MkIff (a -> b) (b -> a)

fwd :: Iff a b -> a -> b
fwd (MkIff f _) = f

bwd :: Iff a b -> b -> a
bwd (MkIff _ g) = g

-- | Subsets of @a@ are predicates, and propositions are types.
type Set (a :: Type) = a %U -> Type

-- | The set @{x | s (tau (sigma x))}@.
type Pre :: forall (u :: Type). (Set (Set u) -> u) -> (u -> Set (Set u)) -> Set u -> u %U -> Type
type family Pre tau sigma s x where
    Pre tau sigma s x = s (tau (sigma x))

-- | The set @{p | forall x. p in sigma x -> x in p}@.
type OmegaD :: forall (u :: Type). (Set (Set u) -> u) -> (u -> Set (Set u)) -> Set u -> Type
data OmegaD tau sigma p where
    MkOmega :: (forall (x :: u). sigma x p -> p x) -> OmegaD tau sigma p

type Omega :: forall (u :: Type). (Set (Set u) -> u) -> (u -> Set (Set u)) -> Set u %U -> Type
type family Omega tau sigma p where
    Omega tau sigma p = OmegaD tau sigma p

-- | The predicate @forall p. p in S -> tau S in p@.
type DeltaD :: forall (u :: Type). (Set (Set u) -> u) -> (u -> Set (Set u)) -> Set (Set u) -> Type
data DeltaD tau sigma bigS where
    MkDelta :: (forall (p :: Set u). bigS p -> p (tau bigS)) -> DeltaD tau sigma bigS

type Delta :: forall (u :: Type). (Set (Set u) -> u) -> (u -> Set (Set u)) -> Set (Set u) %U -> Type
type family Delta tau sigma bigS where
    Delta tau sigma bigS = DeltaD tau sigma bigS

-- | The set @{y | not (Delta (sigma y))}@.
type Bad :: forall (u :: Type). (Set (Set u) -> u) -> (u -> Set (Set u)) -> u %U -> Type
type family Bad tau sigma y where
    Bad tau sigma y = Delta tau sigma (sigma y) -> Void

-- | The law @s in sigma (tau S) <-> {x | tau (sigma x) in s} in S@.
type St (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)) =
    forall (bigS :: Set (Set u)) (s :: Set u). Iff (sigma (tau bigS) s) (bigS (Pre tau sigma s))

runOmega :: forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)) (p :: Set u) (x :: u). OmegaD tau sigma p -> sigma x p -> p x
runOmega (MkOmega d) = d

runDelta :: forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)) (bigS :: Set (Set u)) (p :: Set u). DeltaD tau sigma bigS -> bigS p -> p (tau bigS)
runDelta (MkDelta f) = f

omegaPre ::
    forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)) (p :: Set u) (x :: u).
    St u tau sigma ->
    Omega tau sigma p ->
    sigma x (Pre tau sigma p) ->
    p (tau (sigma x))
omegaPre st d h = runOmega @u @tau @sigma @p @(tau (sigma x)) d (bwd (st @(sigma x) @p) h)

omegaPreAll ::
    forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)) (p :: Set u).
    St u tau sigma ->
    Omega tau sigma p ->
    Omega tau sigma (Pre tau sigma p)
omegaPreAll st d = MkOmega (omegaPre @u @tau @sigma @p st d)

thisP ::
    forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)) (p :: Set u).
    St u tau sigma ->
    Omega tau sigma p ->
    p (tau (Omega tau sigma))
thisP st d = runOmega @u @tau @sigma @p @(tau (Omega tau sigma)) d (bwd (st @(Omega tau sigma) @p) (omegaPreAll @u @tau @sigma @p st d))

deltaAux ::
    forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)) (x :: u) (p :: Set u).
    St u tau sigma ->
    Delta tau sigma (sigma x) ->
    sigma (tau (sigma x)) p ->
    p (tau (sigma (tau (sigma x))))
deltaAux st f h = runDelta @u @tau @sigma @(sigma x) @(Pre tau sigma p) f (fwd (st @(sigma x) @p) h)

applyBad ::
    forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)) (y :: u).
    Bad tau sigma y ->
    Delta tau sigma (sigma y) ->
    Void
applyBad b d = b d

omegaBad ::
    forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)) (x :: u).
    St u tau sigma ->
    sigma x (Bad tau sigma) ->
    Delta tau sigma (sigma x) ->
    Void
omegaBad st e f =
    applyBad @u @tau @sigma @(tau (sigma x))
        (runDelta @u @tau @sigma @(sigma x) @(Bad tau sigma) f e)
        (MkDelta (deltaAux @u @tau @sigma @x st f))

omegaBadAll ::
    forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)).
    St u tau sigma ->
    Omega tau sigma (Bad tau sigma)
omegaBadAll st = MkOmega (omegaBad @u @tau @sigma st)

deltaBadAt ::
    forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)) (p :: Set u).
    St u tau sigma ->
    sigma (tau (Omega tau sigma)) p ->
    p (tau (sigma (tau (Omega tau sigma))))
deltaBadAt st h = thisP @u @tau @sigma @(Pre tau sigma p) st (fwd (st @(Omega tau sigma) @p) h)

-- | Girard's paradox, core (Hurkens): a pair @tau@, @sigma@ with the @sigma (tau S)@ law gives 'Void'.
girardCore ::
    forall (u :: Type) (tau :: Set (Set u) -> u) (sigma :: u -> Set (Set u)).
    St u tau sigma ->
    Void
girardCore st =
    applyBad @u @tau @sigma @(tau (Omega tau sigma))
        (thisP @u @tau @sigma @(Bad tau sigma) st (omegaBadAll @u @tau @sigma st))
        (MkDelta (deltaBadAt @u @tau @sigma st))
