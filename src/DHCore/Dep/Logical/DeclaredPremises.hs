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
    actualExpr,
    actualTyping,
    Body (..),
    EnumArms (..),
    Certificate,
    certify,
    applyCertificate,
) where

import DHCore.Dep.Lemmas (substShiftE)
import DHCore.Dep.Logical.Open.Steps (ncsToSteps, stepsCaseScrut, stepsTrans)
import DHCore.Dep.Sig (AlgEq (AlgEq), Con (MkCon), Is (..), Lookup (..), LookupAlg, Sig, lookupAlgUnique)
import DHCore.Dep.Step (Star (..), Step (SBeta, SCase), StepsTo)
import DHCore.Dep.StrictFields (FieldsReady (ReadyEnd))
import DHCore.Dep.Subst (Hit (HitTerm), SubstAt (SZ), tySubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry (ETerm), HasType (..), KArgs (KArgsNil), SlotsOk (SlotsNil))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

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
    EnumCase ::
        Is sig ->
        Is a ->
        Is b ->
        Is scrutinee ->
        Is arms ->
        LookupAlg sig d [] cs ->
        HasType sig [ETerm (TCon a)] (ECase TMultMany scrutinee (TCon b) arms) (TCon b) ->
        Body sig premise a ModeL d scrutinee ->
        EnumArms sig premise a b cs arms ->
        Body sig premise a ModeL b (ECase TMultMany scrutinee (TCon b) arms)

-- | Logical alternatives in constructor order. Each constructor is nullary.
data EnumArms sig (premise :: TermMode) (a :: Nat) (b :: Nat) (cs :: List Con) (arms :: List Expr) where
    EnumNil :: EnumArms sig premise a b [] []
    EnumCons ::
        Body sig premise a ModeL b arm ->
        EnumArms sig premise a b cs arms ->
        EnumArms sig premise a b (MkCon [] : cs) (arm : arms)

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
bodyActual input actual (EnumCase (Is sig) (Is a) (Is b) (Is scrutinee) (Is arms) alg ordinary scrut branches) =
    case bodyActual input actual scrut of
        ActualL _ _ (ReturnsNullary reached tag trace) -> case lookupAlgUnique alg reached of
            AlgEq Refl Refl -> case enumArmActual input actual branches tag of
                EnumArmResult branch (ReturnsNullary resultAlg resultTag resultTrace) ->
                    let replacement = termRepl input
                        caseExpr = ECase TMultMany scrutinee (TCon b) arms
                        closed = substE Zero replacement caseExpr
                        sub = SZ (Is (ETerm (TCon a))) (HitTerm (Is input) (actualTyping actual))
                        typed = tySubst sig Zero [ETerm (TCon a)] [] (RANom (replCo replacement)) input caseExpr sub ordinary
                     in ActualL
                            (Is closed)
                            typed
                            (ReturnsNullary resultAlg resultTag (stepsTrans (ncsToSteps (stepsCaseScrut trace)) (StarStep (SCase ReadyEnd branch) resultTrace)))

-- | The selected substituted alternative and its result.
data EnumArmResult sig (b :: Nat) (arms :: List Expr) (tag :: Nat) where
    EnumArmResult :: Lookup arms tag arm -> ReturnsNullary sig b arm -> EnumArmResult sig b arms tag

-- | Select the same constructor position after substituting the binder.
enumArmActual ::
    foreach (input :: Expr) ->
    Actual sig premise a input ->
    EnumArms sig premise a b cs arms ->
    Lookup cs tag (MkCon []) ->
    EnumArmResult sig b (substEs Zero (termRepl input) arms) tag
enumArmActual input actual (EnumCons proof _) LHere = case bodyActual input actual proof of
    ActualL _ _ result -> EnumArmResult LHere result
enumArmActual input actual (EnumCons _ rest) (LThere tag) = case enumArmActual input actual rest tag of
    EnumArmResult branch result -> EnumArmResult (LThere branch) result
enumArmActual _ _ EnumNil tag = case tag of {}

-- | Recover the retained closed term.
actualExpr :: Actual sig mode d e -> Is e
actualExpr (ActualP e _) = e
actualExpr (ActualL e _ _) = e
