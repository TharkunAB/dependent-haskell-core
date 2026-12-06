{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Call-by-name reduction and progress. The evaluator is in "DHCore.Run".

See Note [Call-by-name reduction].
-}
module DHCore.Eval (
    Value (..),
    Step (..),
    Star (..),
    StepsTo,
    Progress (..),
    progress (..),
    Picked (..),
    pickAlt (..),
) where

import DHCore.Check (lookupUnique)
import DHCore.Expr (Expr (..))
import DHCore.Subst (applyArgs, substE, substTE)
import DHCore.Type (Ty (..))
import DHCore.Typing (AltsOk (..), Decl (..), HasType (..), Lookup (..), Sig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Call-by-name reduction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC Core has a lazy semantics. The reduction relation 'Step' is call by name:
a beta step substitutes the argument without evaluating it, and no rule
reduces an argument. Call by need has the same results and shares the work;
an evaluator with sharing is future work.

A case of a constructor value applies the alternative of that constructor to
the fields (Note [Case alternatives as functions] in "DHCore.Expr"). A 'ELet'
substitutes its right-hand side without evaluating it, and an 'EFix' unfolds
one time.

A type abstraction is a value, as in System F. GHC erases type abstractions,
so in GHC @/\a. undefined@ is bottom, but here it is a value. The two
semantics agree on terms of a non-polymorphic type.

The rules use 'substE' and 'substTE' in their indices, so a 'Step' between
two concrete expressions can be checked at compile time.
-}

-- | Closed values.
type Value :: Expr -> Type
data Value e where
    VLam :: Value (ELam a b)
    VTLam :: Value (ETLam b)
    VCon :: Value (ECon d i ts es)

-- | One call-by-name reduction step. See Note [Call-by-name reduction].
type Step :: Expr -> Expr -> Type
data Step e e' where
    SBeta :: Step (EApp (ELam a b) e) (substE Zero e b)
    STBeta :: Step (ETApp (ETLam b) t) (substTE Zero t b)
    SAppL :: Step f f' -> Step (EApp f e) (EApp f' e)
    STAppL :: Step e e' -> Step (ETApp e t) (ETApp e' t)
    SCase :: Lookup alts i alt -> Step (ECase (ECon d i ts es) r alts) (applyArgs alt es)
    SCaseScrut :: Step e e' -> Step (ECase e r alts) (ECase e' r alts)
    SLet :: Step (ELet a e b) (substE Zero e b)
    SFix :: Step (EFix a e) (substE Zero (EFix a e) e)

-- | The reflexive and transitive closure of 'Step'.
type StepsTo = Star Step

-- | A closed typed expression is a value or takes a step.
data Progress (e :: Expr) where
    Done :: Value e -> Progress e
    Next :: foreach (e' :: Expr) -> Step e e' -> Progress e

-- | Progress for closed well-typed expressions.
progress ::
    forall (sig :: Sig) (a :: Ty).
    foreach (e :: Expr) ->
    HasType sig Zero [] e a ->
    Progress e
progress (EVar _) (TyVar p) = case p of {}
progress (ELam _ _) _ = Done VLam
progress (ETLam _) _ = Done VTLam
progress (ECon _ _ _ _) _ = Done VCon
progress (EApp f e) (TyApp df _) = case progress f df of
    Next f' s -> Next (EApp f' e) (SAppL s)
    Done v -> appStep f e v df
progress (ETApp e t) (TyTApp _ de) = case progress e de of
    Next e' s -> Next (ETApp e' t) (STAppL s)
    Done v -> tappStep e t v de
progress (ECase e r alts) (TyCase de l _ _ ok) = case progress e de of
    Next e' s -> Next (ECase e' r alts) (SCaseScrut s)
    Done v -> caseStep e r alts v de l ok
progress (ELet _ e b) _ = Next (substE Zero e b) SLet
progress (EFix a e) _ = Next (substE Zero (EFix a e) e) SFix

{- | Canonical forms at a function type: the value is a lambda, so the
application takes a beta step.
-}
appStep ::
    forall (sig :: Sig) (a :: Ty) (b :: Ty).
    foreach (f :: Expr) (e :: Expr) ->
    Value f ->
    HasType sig Zero [] f (TArr a b) ->
    Progress (EApp f e)
appStep (ELam _ body) e VLam _ = Next (substE Zero e body) SBeta
appStep (ETLam _) _ VTLam d = case d of {}
appStep (ECon _ _ _ _) _ VCon d = case d of {}
appStep (EVar _) _ v _ = case v of {}
appStep (EApp _ _) _ v _ = case v of {}
appStep (ETApp _ _) _ v _ = case v of {}
appStep (ECase _ _ _) _ v _ = case v of {}
appStep (ELet _ _ _) _ v _ = case v of {}
appStep (EFix _ _) _ v _ = case v of {}

-- | Canonical forms at a universal type: the value is a type abstraction.
tappStep ::
    forall (sig :: Sig) (b :: Ty).
    foreach (e :: Expr) (t :: Ty) ->
    Value e ->
    HasType sig Zero [] e (TAll b) ->
    Progress (ETApp e t)
tappStep (ETLam body) t VTLam _ = Next (substTE Zero t body) STBeta
tappStep (ELam _ _) _ VLam d = case d of {}
tappStep (ECon _ _ _ _) _ VCon d = case d of {}
tappStep (EVar _) _ v _ = case v of {}
tappStep (EApp _ _) _ v _ = case v of {}
tappStep (ETApp _ _) _ v _ = case v of {}
tappStep (ECase _ _ _) _ v _ = case v of {}
tappStep (ELet _ _ _) _ v _ = case v of {}
tappStep (EFix _ _) _ v _ = case v of {}

{- | Canonical forms at a datatype: the value is a constructor application,
so the case takes the alternative of that constructor.
-}
caseStep ::
    forall (sig :: Sig) (d :: Nat) (ts :: List Ty) (k :: Nat) (cs :: List (List Ty)) (g :: List Ty).
    foreach (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    Value e ->
    HasType sig Zero g e (TCon d ts) ->
    Lookup sig d (MkDecl k cs) ->
    AltsOk sig Zero g alts cs ts r ->
    Progress (ECase e r alts)
caseStep (ECon _ _ _ es) _ alts VCon (TyCon l' lc _ _) l ok = case lookupUnique l l' of
    Refl -> case pickAlt alts ok lc of
        Picked alt la -> Next (applyArgs alt es) (SCase la)
caseStep (ELam _ _) _ _ VLam d _ _ = case d of {}
caseStep (ETLam _) _ _ VTLam d _ _ = case d of {}
caseStep (EVar _) _ _ v _ _ _ = case v of {}
caseStep (EApp _ _) _ _ v _ _ _ = case v of {}
caseStep (ETApp _ _) _ _ v _ _ _ = case v of {}
caseStep (ECase _ _ _) _ _ v _ _ _ = case v of {}
caseStep (ELet _ _ _) _ _ v _ _ _ = case v of {}
caseStep (EFix _ _) _ _ v _ _ _ = case v of {}

-- | An alternative at a known position.
data Picked (alts :: List Expr) (i :: Nat) where
    Picked :: foreach (alt :: Expr) -> Lookup alts i alt -> Picked alts i

{- | Find the alternative of constructor @i@. The typing of the alternatives
shows that it exists.
-}
pickAlt ::
    forall sig n g cs ts r i fs.
    foreach (alts :: List Expr) ->
    AltsOk sig n g alts cs ts r ->
    Lookup cs i fs ->
    Picked alts i
pickAlt [] AltsNil lc = case lc of {}
pickAlt (alt : _) (AltsCons _ _) LHere = Picked alt LHere
pickAlt (_ : alts) (AltsCons _ ok) (LThere lc) = case pickAlt alts ok lc of
    Picked a la -> Picked a (LThere la)
