{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Declaration and application for unary first-order Core over nullary datatypes.
module DHCore.Dep.Logical.DeclaredPremises (
    Premises (..),
    argumentMode (..),
    FirstOrderArrow,
    Nullary,
    ReturnsNullary (..),
    Actual (..),
    Body (..),
    Certificate,
    certify,
    applyCertificate,
) where

import DHCore.Dep.Lemmas (substShiftE)
import DHCore.Dep.Sig (Con (MkCon), Is (..), Lookup, LookupAlg, Sig)
import DHCore.Dep.Step (Star (..), Step (SBeta), StepsTo)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (HasType (..), KArgs (KArgsNil), SlotsOk (SlotsNil))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | The premises under which the provider proved its result.
data Premises = DeclaredPremises | AllFinitePremises

-- | A legacy certificate requires a logical argument at either arrow mode.
argumentMode :: Premises -> TermMode -> TermMode
argumentMode DeclaredPremises tm = tm
argumentMode AllFinitePremises _ = ModeL

-- | The ordinary non-dependent arrow in this fragment.
type FirstOrderArrow tm a b = TArr tm (TTm (EMatch Unmatchable)) TMultMany (TCon a) (TCon b)

-- | A constructor with no parameters, fields or evidence slots.
type Nullary d j = ECon d j [] [] [] [] []

-- | Reducibility at a ground type in this fragment.
data ReturnsNullary sig (d :: Nat) (e :: Expr) where
    ReturnsNullary ::
        LookupAlg sig d [] cs ->
        Lookup cs j (MkCon []) ->
        StepsTo sig [] e (Nullary d j) ->
        ReturnsNullary sig d e

-- | Actual premises for a closed argument. Both cases retain ordinary typing.
data Actual sig (tm :: TermMode) (d :: Nat) (e :: Expr) where
    ActualP :: Is e -> HasType sig [] e (TCon d) -> Actual sig ModeP d e
    ActualL :: Is e -> HasType sig [] e (TCon d) -> ReturnsNullary sig d e -> Actual sig ModeL d e

{- Note [First-order declaration premises]
   The first mode records the evidence available for the binder. The
   second records the evidence required for the body or operand. A
   programmatic binder can be passed to a programmatic operand position.
   Returning the binder requires logical evidence.

   A linked application refers to a closed, previously certified provider.
   The shifted provider in the body makes ordinary Core substitution
   agree with the abstract application rule.

   The distinction between the two arrow premises follows SNPiL and SNPiP
   in DHCore.Dep.SystemDE.LogicalRel.
-}

-- | Body checking under one declared premise.
data Body sig (premise :: TermMode) (a :: Nat) (mode :: TermMode) (d :: Nat) (e :: Expr) where
    ParameterP :: Body sig premise a ModeP a (EVar Zero)
    ParameterL :: Body sig ModeL a ModeL a (EVar Zero)
    Constructor ::
        Is d ->
        Is j ->
        LookupAlg sig d [] cs ->
        Lookup cs j (MkCon []) ->
        Body sig premise a ModeL d (Nullary d j)
    UseProgrammatically :: Body sig premise a ModeL d e -> Body sig premise a ModeP d e
    Apply ::
        Certificate sig policy tm dom d f ->
        Body sig premise a (argumentMode policy tm) dom e ->
        Body sig premise a ModeL d (EApp (shiftE Zero f) e)

{- | The application guarantee of a checked first-order declaration.
The constructor is private. 'certify' proves the guarantee from the body.
-}
data Certificate sig (policy :: Premises) (tm :: TermMode) (a :: Nat) (b :: Nat) (f :: Expr) where
    Certified ::
        Is f ->
        HasType sig [] f (FirstOrderArrow tm a b) ->
        (foreach (e :: Expr) -> Actual sig (argumentMode policy tm) a e -> ReturnsNullary sig b (EApp f e)) ->
        Certificate sig policy tm a b f

-- | Prove a declaration from ordinary kernel typing and a checked body.
certify ::
    foreach (tm :: TermMode) (a :: Nat) (body :: Expr) ->
    HasType sig [] (ELam tm TMultMany (TCon a) body) (FirstOrderArrow tm a b) ->
    Body sig (argumentMode policy tm) a ModeL b body ->
    Certificate sig policy tm a b (ELam tm TMultMany (TCon a) body)
certify tm a eBody ty body =
    Certified
        (Is (ELam tm TMultMany (TCon a) eBody))
        ty
        ( \e input -> case bodyActual e input body of
            ActualL _ _ (ReturnsNullary alg con steps) -> ReturnsNullary alg con (StarStep SBeta steps)
        )

-- | Apply a checked declaration using its provider's premises.
applyCertificate ::
    Certificate sig policy tm a b f ->
    Actual sig (argumentMode policy tm) a e ->
    Actual sig ModeL b (EApp f e)
applyCertificate (Certified (Is f) ty result) actual = case actualExpr actual of
    Is e -> ActualL (Is (EApp f e)) (TyApp ty (actualTyping actual)) (result e actual)

-- | Forget reducibility and keep ordinary typing.
actualTyping :: Actual sig mode d e -> HasType sig [] e (TCon d)
actualTyping (ActualP _ ty) = ty
actualTyping (ActualL _ ty _) = ty

-- | Interpret a checked body in its argument's actual premise.
bodyActual ::
    foreach (input :: Expr) ->
    Actual sig premise a input ->
    Body sig premise a mode d body ->
    Actual sig mode d (substE Zero (termRepl input) body)
bodyActual input actual ParameterP = ActualP (Is input) (actualTyping actual)
bodyActual _ actual ParameterL = actual
bodyActual _ _ (Constructor (Is d) (Is j) alg con) = ActualL (Is (ECon d j [] [] [] [] [])) (TyCon alg con KArgsNil SlotsNil) (ReturnsNullary alg con StarRefl)
bodyActual input actual (UseProgrammatically body) =
    case bodyActual input actual body of
        ActualL e ty _ -> ActualP e ty
bodyActual input actual (Apply checked@(Certified (Is f) _ _) arg) =
    case substShiftE Zero (termRepl input) f of
        Refl -> applyCertificate checked (bodyActual input actual arg)

-- | Recover the retained closed term.
actualExpr :: Actual sig mode d e -> Is e
actualExpr (ActualP e _) = e
actualExpr (ActualL e _ _) = e
