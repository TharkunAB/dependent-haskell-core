{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Instantiate a checked family branch at arguments in an arbitrary context.
module DHCore.Dep.Check.Declarations (EndKinds (..), familyKinds, newtypeKinds, instantiateKind) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Context (Insert (..))
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Family.Equation (FamilyRule (..), patternArgs (..))
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Indexed.Fixed (fixedTy)
import DHCore.Dep.Meta (kArgsToKind)
import DHCore.Dep.Sig (Is (..), lookupVal)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), kindSubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (kindWk)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A schema together with its kinding derivation.
data Scheme sig ps where
    Scheme :: foreach (t :: Ty) -> HasKind sig ps t KType -> Scheme sig ps

generalKind ::
    forall sig.
    foreach (ps :: List Entry) (ks :: List Kind) (t :: Ty) ->
    WfKinds sig ps ks -> HasKind sig (paramCtxAcc ps ks) t KType -> Scheme sig ps
generalKind _ [] t WfKindsNil h = Scheme t h
generalKind ps (k : ks) t (WfKindsCons wk _ rest) h = case generalKind (EType k : ps) ks t rest h of
    Scheme body hb -> Scheme (TAll (TTm (EMatch Unmatchable)) k body) (KAll (KTm TyMatch Refl) wk hb)

-- | Weaken a closed type without changing its syntax.
raiseClosed ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    shiftTy Zero t :~: t -> HasKind sig [] t KType -> HasKind sig g t KType
raiseClosed _ [] _ _ h = h
raiseClosed sig (_ : g) t eq h = case eq of
    Refl -> kindWk sig Zero g t InsZ (raiseClosed sig g t Refl h)

-- | Instantiate one quantified type for each checked argument.
applyTypes ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (ts :: List Ty)
        (ks :: List Kind)
        (env :: List Ty)
        (schema :: Ty)
        (want :: Ty) ->
    KArgs sig g ts ks env -> HasKind sig g schema KType -> Maybe (HasKind sig g want KType)
applyTypes _ _ [] [] _ t want KArgsNil h = eqTy t want >>=? \Refl -> Just h
applyTypes sig g (t : ts) (k : ks) env (TAll _ dom body) want (KArgsCons kt tailArgs) (KAll _ _ h) =
    eqKind (substParamsKind env k) dom >>=? \Refl ->
        applyTypes
            sig
            g
            ts
            ks
            (t : env)
            (instTy body t)
            want
            tailArgs
            ( kindSubst
                sig
                Zero
                (EType dom : g)
                g
                (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))))
                (unreflect t)
                body
                (SZ (Is (EType dom)) (HitType (Is t) kt))
                h
            )
applyTypes _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiate the stored generic derivation; equality checks validate the computed index.
instantiateKind ::
    foreach (sig :: Sig) (g :: List Entry) (binds :: List Kind) (ts :: List Ty) (rhs :: Ty) ->
    WfKinds sig [] binds ->
    HasKind sig (paramCtx binds) rhs KType ->
    KArgs sig g ts binds [] ->
    Maybe (HasKind sig g (substParams (revTys ts) rhs) KType)
instantiateKind sig g binds ts rhs wb hk ka =
    case generalKind [] binds rhs wb hk of
        Scheme schema hs ->
            I.elaborateTy Zero Zero schema >>=? \(I.ImageTy (Is tree) Refl) ->
                applyTypes
                    sig
                    g
                    ts
                    binds
                    []
                    schema
                    (substParams (revTys ts) rhs)
                    ka
                    (raiseClosed sig g schema (fixedTy Zero tree) hs)

familyRulesAt :: WfDecls sig ds -> Lookup ds f (MkFamilyDecl ks mode rules) -> WfFamilyRules sig ks rules
familyRulesAt WfDeclsNil l = case l of {}
familyRulesAt (WfDeclsFamily _ _ wr _) LHere = wr
familyRulesAt (WfDeclsCons _ _ ws) (LThere l) = familyRulesAt ws l
familyRulesAt (WfDeclsNew _ ws) (LThere l) = familyRulesAt ws l
familyRulesAt (WfDeclsFamily _ _ _ ws) (LThere l) = familyRulesAt ws l

-- | The two endpoints of a lifted coercion have kind Type.
data EndKinds sig g a b where
    EndKinds :: HasKind sig g a KType -> HasKind sig g b KType -> EndKinds sig g a b

data RuleKind sig ks binds ps rhs where
    RuleKind ::
        WfKinds sig [] binds ->
        KArgs sig (paramCtx binds) (patternArgs Zero ps) ks [] ->
        HasKind sig (paramCtx binds) rhs KType ->
        RuleKind sig ks binds ps rhs

ruleKindAt :: WfFamilyRules sig ks rules -> Lookup rules i (MkFamilyRule binds ps rhs) -> RuleKind sig ks binds ps rhs
ruleKindAt WfRulesNil l = case l of {}
ruleKindAt (WfRulesCons wb _ lhs hk _ _) LHere = RuleKind wb lhs hk
ruleKindAt (WfRulesCons _ _ _ _ _ wr) (LThere l) = ruleKindAt wr l

-- | Recover the two kinds from a checked family rule and the actual captures.
familyKinds ::
    forall {ks} {mode} {rules} {ps} {binds} {rhs} {i}.
    foreach (sig :: Sig) (g :: List Entry) (f :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    Lookup sig f (MkFamilyDecl ks mode rules) ->
    Lookup rules i (MkFamilyRule binds ps rhs) ->
    KArgs sig g ts binds [] ->
    Maybe (EndKinds sig g (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))) (substParams (revTys ts) rhs))
familyKinds sig g f ts ws l li ka = case lookupVal sig l of
    Is (MkFamilyDecl _ _ rules) -> case lookupVal rules li of
        Is (MkFamilyRule binds ps rhs) -> case ruleKindAt (familyRulesAt ws l) li of
            RuleKind wb lhs hk ->
                instantiateKind sig g binds ts (TFam f (patternArgs Zero ps)) wb (KFamily l lhs) ka >>=? \kl ->
                    instantiateKind sig g binds ts rhs wb hk ka >>=? \kr -> Just (EndKinds kl kr)

newAt :: WfDecls sig ds -> Lookup ds d (MkNewDecl ks rep) -> WfNew sig ks rep
newAt WfDeclsNil l = case l of {}
newAt (WfDeclsNew w _) LHere = w
newAt (WfDeclsNew _ ws) (LThere l) = newAt ws l
newAt (WfDeclsCons _ _ ws) (LThere l) = newAt ws l
newAt (WfDeclsFamily _ _ _ ws) (LThere l) = newAt ws l

-- | Instantiate a checked newtype representation at the actual parameters.
newtypeKinds ::
    forall {ks} {rep}.
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    Lookup sig d (MkNewDecl ks rep) ->
    KArgs sig g ts ks [] ->
    Maybe (EndKinds sig g (tConApp d ts) (substParams (revTys ts) rep))
newtypeKinds sig g d ts ws l ka = case lookupVal sig l of
    Is (MkNewDecl ks rep) -> case newAt ws l of
        WfNew wb hk _ ->
            instantiateKind sig g ks ts rep wb hk ka >>=? \kr ->
                Just (EndKinds (kArgsToKind d ts ks Refl l ka) kr)
