{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Finite results of saturated, first-order binary Core declarations.
module DHCore.Dep.Logical.DeclaredBinaryPremises (
    BinaryArrow,
    binaryArrow,
    BinaryBody (..),
    BinaryArms (..),
    BinaryCertificate,
    certifyBinary,
    binaryPremises,
    applyBinary,
) where

import DHCore.Dep.Lemmas (substShiftE)
import DHCore.Dep.Logical.DeclaredPremises (Actual (..), Nullary, Premises, ReturnsNullary (..), actualExpr, actualTyping, argumentMode (..))
import DHCore.Dep.Logical.Open.Steps (ncsToSteps, stepsCaseScrut, stepsTrans)
import DHCore.Dep.Sig (AlgEq (AlgEq), Con (MkCon), Is (..), Lookup (..), LookupAlg, lookupAlgUnique)
import DHCore.Dep.Step (Star (..), Step (SAppL, SBeta, SCase))
import DHCore.Dep.StrictFields (FieldsReady (ReadyEnd))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (HasType (TyApp))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The unrestricted arrow from two ground domains to a ground result.
type BinaryArrow tm1 tm2 a b d =
    TArr tm1 (TTm (EMatch Unmatchable)) TMultMany (TCon a) (TArr tm2 (TTm (EMatch Unmatchable)) TMultMany (TCon b) (TCon d))

-- | Construct the binary arrow checked by the certificate.
binaryArrow :: foreach (tm1 :: TermMode) (tm2 :: TermMode) (a :: Nat) (b :: Nat) (d :: Nat) -> Is (BinaryArrow tm1 tm2 a b d)
binaryArrow tm1 tm2 a b d =
    Is (TArr tm1 (TTm (EMatch Unmatchable)) TMultMany (TCon a) (TArr tm2 (TTm (EMatch Unmatchable)) TMultMany (TCon b) (TCon d)))

-- | A body whose result follows from the indicated argument premises.
data BinaryBody sig (p :: TermMode) (q :: TermMode) (a :: Nat) (b :: Nat) (d :: Nat) (e :: Expr) where
    FirstParameter :: BinaryBody sig ModeL q a b a (EVar (Succ Zero))
    SecondParameter :: BinaryBody sig p ModeL a b b (EVar Zero)
    BinaryConstructor :: LookupAlg sig d [] cs -> Lookup cs tag (MkCon []) -> BinaryBody sig p q a b d (Nullary d tag)
    BinaryCase ::
        LookupAlg sig s [] cs ->
        BinaryBody sig p q a b s scrutinee ->
        BinaryArms sig p q a b d cs arms ->
        BinaryBody sig p q a b d (ECase TMultMany scrutinee (TCon d) arms)

-- | One result derivation per nullary constructor, in constructor order.
data BinaryArms sig (p :: TermMode) (q :: TermMode) (a :: Nat) (b :: Nat) (d :: Nat) (cs :: List Con) (arms :: List Expr) where
    BinaryNil :: BinaryArms sig p q a b d [] []
    BinaryCons ::
        BinaryBody sig p q a b d arm ->
        BinaryArms sig p q a b d cs arms ->
        BinaryArms sig p q a b d (MkCon [] : cs) (arm : arms)

{- | A checked declaration and its saturated application guarantee.
The premises follow the declared arrow modes or the legacy all-finite policy.
-}
data BinaryCertificate sig policy tm1 tm2 a b d f where
    CertifiedBinary ::
        Is policy ->
        Is f ->
        HasType sig [] f (BinaryArrow tm1 tm2 a b d) ->
        ( foreach (x :: Expr) (y :: Expr) ->
          Actual sig (argumentMode policy tm1) a x ->
          Actual sig (argumentMode policy tm2) b y ->
          ReturnsNullary sig d (EApp (EApp f x) y)
        ) ->
        BinaryCertificate sig policy tm1 tm2 a b d f

-- | Prove the result guarantee from ordinary typing and the open body.
certifyBinary ::
    foreach (policy :: Premises) (tm1 :: TermMode) (tm2 :: TermMode) (a :: Nat) (b :: Nat) (body :: Expr) ->
    HasType sig [] (ELam tm1 TMultMany (TCon a) (ELam tm2 TMultMany (TCon b) body)) (BinaryArrow tm1 tm2 a b d) ->
    BinaryBody sig (argumentMode policy tm1) (argumentMode policy tm2) a b d body ->
    BinaryCertificate sig policy tm1 tm2 a b d (ELam tm1 TMultMany (TCon a) (ELam tm2 TMultMany (TCon b) body))
certifyBinary policy tm1 tm2 a b body ty proof =
    CertifiedBinary
        (Is policy)
        (Is (ELam tm1 TMultMany (TCon a) (ELam tm2 TMultMany (TCon b) body)))
        ty
        ( \x y first second -> case bodyResult x y first second proof of
            ReturnsNullary alg tag trace -> ReturnsNullary alg tag (StarStep (SAppL SBeta) (StarStep SBeta trace))
        )

-- | Report the policy established by the certificate.
binaryPremises :: BinaryCertificate sig policy tm1 tm2 a b d f -> Premises
binaryPremises (CertifiedBinary (Is policy) _ _ _) = policy

-- | Apply a checked declaration to two arguments with the required evidence.
applyBinary ::
    BinaryCertificate sig policy tm1 tm2 a b d f ->
    Actual sig (argumentMode policy tm1) a x ->
    Actual sig (argumentMode policy tm2) b y ->
    Actual sig ModeL d (EApp (EApp f x) y)
applyBinary (CertifiedBinary _ (Is f) ty result) first second =
    case (actualExpr first, actualExpr second) of
        (Is x, Is y) ->
            ActualL (Is (EApp (EApp f x) y)) (TyApp (TyApp ty (actualTyping first)) (actualTyping second)) (result x y first second)

{- Note [Closing a binary body]
   The first beta step substitutes at depth one because the inner lambda
   remains. It shifts the first argument under that lambda. The second beta
   step substitutes at depth zero. For the first parameter it cancels the
   shift. A case lifts the scrutinee trace before reducing its selected arm.
   The ordinary typing of the complete application follows from TyApp twice.
-}

-- | Substitute the two arguments in beta order.
type ClosedBody x y e = substE Zero (termRepl y) (substE (Succ Zero) (shiftRepl Zero (termRepl x)) e)

-- | Substitute the two arguments in a list of zero-field arms.
type ClosedArms x y arms = substEs Zero (termRepl y) (substEs (Succ Zero) (shiftRepl Zero (termRepl x)) arms)

-- | Interpret a checked open body under two actual premises.
bodyResult ::
    foreach (x :: Expr) (y :: Expr) ->
    Actual sig p a x ->
    Actual sig q b y ->
    BinaryBody sig p q a b d e ->
    ReturnsNullary sig d (ClosedBody x y e)
bodyResult x y (ActualL _ _ result) _ FirstParameter =
    case substShiftE Zero (termRepl y) x of
        Refl -> result
bodyResult _ _ _ (ActualL _ _ result) SecondParameter = result
bodyResult _ _ _ _ (BinaryConstructor alg tag) = ReturnsNullary alg tag StarRefl
bodyResult x y first second (BinaryCase alg scrutinee arms) =
    case bodyResult x y first second scrutinee of
        ReturnsNullary reached tag trace -> case lookupAlgUnique alg reached of
            AlgEq Refl Refl -> case armResult x y first second arms tag of
                SelectedArm branch (ReturnsNullary resultAlg resultTag resultTrace) ->
                    ReturnsNullary resultAlg resultTag (stepsTrans (ncsToSteps (stepsCaseScrut trace)) (StarStep (SCase ReadyEnd branch) resultTrace))

-- | A selected arm at its tag after both substitutions.
data SelectedArm sig d (arms :: List Expr) tag where
    SelectedArm :: Lookup arms tag arm -> ReturnsNullary sig d arm -> SelectedArm sig d arms tag

-- | Substitute and interpret only the arm that the case selects.
armResult ::
    foreach (x :: Expr) (y :: Expr) ->
    Actual sig p a x ->
    Actual sig q b y ->
    BinaryArms sig p q a b d cs arms ->
    Lookup cs tag (MkCon []) ->
    SelectedArm sig d (ClosedArms x y arms) tag
armResult x y first second (BinaryCons proof _) LHere =
    SelectedArm LHere (bodyResult x y first second proof)
armResult x y first second (BinaryCons _ proofs) (LThere tag) =
    case armResult x y first second proofs tag of
        SelectedArm branch result -> SelectedArm (LThere branch) result
armResult _ _ _ _ BinaryNil tag = case tag of {}
