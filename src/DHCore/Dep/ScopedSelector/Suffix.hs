{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | A finite local beta sequence with a checked exit to the outer context.
module DHCore.Dep.ScopedSelector.Suffix (Suffix (..), Result (..), certify (..)) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Check (CheckRoles, check)
import DHCore.Dep.Eq (eqE)
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftShiftRTerm, substSubstRTerm)
import DHCore.Dep.EraseThm.Step
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Reduce as I
import DHCore.Dep.ScopedSelector.Runtime (cancel)
import DHCore.Dep.ScopedSelector.Scope
import DHCore.Dep.Step (Step)
import DHCore.Dep.Syntax hiding (RCoApp)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (LESucc), LTNat, leRefl)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A beta step at the head of an application is stable under runtime substitution.
substBeta :: foreach (c :: Nat) (s :: RTerm) (e :: RTerm) -> RStep e e' -> Maybe (RStep (substRTerm c s e) (substRTerm c s e'))
substBeta c s (RApp (RLam b) arg) RSBeta = case substSubstRTerm Zero c LEZero s arg b of Refl -> Just RSBeta
substBeta c s (RUnbox (RBox b)) RSUnbox = case substSubstRTerm Zero c LEZero s RAbsurd b of Refl -> Just RSUnbox
substBeta c s (RCoApp (RCoLam b)) RSCoBeta = case substSubstRTerm Zero c LEZero s RAbsurd b of Refl -> Just RSCoBeta
substBeta c s (RApp f _) (RSAppL st) = RSAppL <$> substBeta c s f st
substBeta c s (RUnbox f) (RSUnboxCong st) = RSUnboxCong <$> substBeta c s f st
substBeta c s (RCoApp f) (RSCoAppCong st) = RSCoAppCong <$> substBeta c s f st
substBeta _ _ _ _ = Nothing

-- | The field and witness substitutions both disappear from a raised outer expression.
exitR :: foreach (p :: Expr) (e :: Expr) -> ClosedR p (shiftE Zero (shiftE Zero e)) :~: eraseTerm e
exitR p e = case eraseShift Zero (shiftE Zero e) of
    Refl -> case eraseShift Zero e of
        Refl -> case shiftShiftRTerm @Zero @Zero LEZero (eraseTerm e) of
            Refl -> case cancel (Succ Zero) (ETy TMatchability) (shiftE Zero e) of
                Refl -> cancel Zero p e

-- | Each local beta retains its typing and one closed runtime step. The final result is checked outside both binders.
data Suffix sig g p e r out where
    Exit :: e :~: shiftE Zero (shiftE Zero out) -> ClosedR p e :~: eraseTerm out -> LTNat (headCastWeight out) (Succ (headCastWeight out)) -> Suffix sig g p e r out
    More :: Is e' -> Scope sig g p e' r -> Step sig ctx e e' -> RStep (ClosedR p e) (ClosedR p e') -> Suffix sig g p e' r out -> Suffix sig g p e r out

-- | The final expression is checked at the original result type in the outer context.
data Result sig g p e r where
    Result :: Is out -> HasType sig g out r -> Suffix sig g p e r out -> Result sig g p e r

-- | Try the checked outer result before reducing another local redex.
certify :: foreach (fuel :: Nat) (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (p :: Expr) (e :: Expr) (r :: Ty) -> Scope sig g p e r -> Maybe (Result sig g p e r)
certify fuel sig cr g p e r (Scope (Is k) (Is b) dp de) =
    let eraseBinder = substE Zero (termRepl (ETy TMatchability))
        out = eraseBinder (eraseBinder e)
     in case eqE e (shiftE Zero (shiftE Zero out)) of
            Just Refl -> do
                dout <- check sig cr g out r
                pure (Result (Is out) dout (Exit Refl (exitR p out) (LESucc (leRefl (headCastWeight out)))))
            Nothing -> case fuel of
                Zero -> Nothing
                Succ n -> do
                    let depth = Succ (Succ (lenCtx g))
                    I.ImageE (Is scoped) Refl <- I.elaborateE depth depth e
                    I.Reduced next st <- I.reduce @(ETerm b : EType k : g) depth depth sig scoped
                    let e' = I.forgetE next
                    case eraseStepW sig e de st of
                        SimZeroW{} -> Nothing
                        SimOneW rs -> do
                            r1 <- substBeta (Succ Zero) RAbsurd (eraseTerm e) rs
                            r2 <- substBeta Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm e)) r1
                            dt <- check sig cr (ETerm b : EType k : g) e' (shiftTy Zero (shiftTy Zero r))
                            let state = Scope (Is k) (Is b) dp dt
                            Result out dout rest <- certify n sig cr g p e' r state
                            pure (Result out dout (More (Is e') state st r2 rest))
