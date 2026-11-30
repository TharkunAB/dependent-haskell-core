{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Progress for the second kernel: a closed typed expression is a value or
takes a step. The step relation is in "DHCore.Dep.Step". The push of a cast
into a constructor needs consistency ('DHCore.Dep.Complete.closedCon'): the
right type of the coercion is a datatype type, and 'coRight' computes it.
-}
module DHCore.Dep.Eval (
    Progress (..),
    progress (..),
) where

import DHCore.Dep.Complete (closedCon, complete)
import DHCore.Dep.Consistency (JoinCon (..), JoinPro (..), joinPro)
import DHCore.Dep.Context
import DHCore.Dep.Ends (coRight)
import DHCore.Dep.Fresh (Neq (..))
import DHCore.Dep.Preserve (CoEndsOk (..), coEndsOk)
import DHCore.Dep.Sig (lookupUnique)
import DHCore.Dep.Step
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | A closed typed expression is a value or takes a step. The parameters are
in the order of their first use in the fields
(repros/RetainedFieldOrderLint.hs).
-}
data Progress (sig :: Sig) (e :: Expr) where
    Done :: Value e -> Progress sig e
    Next :: foreach (e' :: Expr) -> Step sig e e' -> Progress sig e

-- | Progress for closed well-typed expressions.
progress :: forall a. foreach (sig :: Sig) (e :: Expr) -> HasType sig [] e a -> Progress sig e
progress _ (EVar _) (TyVar l) = case l of {}
progress _ (EVar _) (TyVarR l) = case l of {}
progress _ (EVar _) (TyVarTR l) = case l of {}
progress _ (ELam _ _) _ = Done VLam
progress _ (ELamR _ _) _ = Done VLamR
progress _ (ETLam _ _) _ = Done VTLam
progress _ (ECoLam _ _ _) _ = Done VCoLam
progress _ (ECon _ _ _ _ _ _) _ = Done VCon
progress sig (EApp f e) (TyApp df _) = case progress sig f df of
    Next f' s -> Next (EApp f' e) (SAppL s)
    Done v -> appStep f e v df
progress sig (EApp f e) (TyAppR df _) = case progress sig f df of
    Next f' s -> Next (EApp f' e) (SAppL s)
    Done v -> appStepR f e v df
progress sig (ETApp e t) (TyTApp de _) = case progress sig e de of
    Next e' s -> Next (ETApp e' t) (STAppL s)
    Done v -> tappStep e t v de
progress sig (ECoApp f co) (TyCoApp df _) = case progress sig f df of
    Next f' s -> Next (ECoApp f' co) (SCoAppL s)
    Done v -> coappStep f co v df
progress sig (ECast e co) (TyCast de dco _) = case progress sig e de of
    Next e' s -> Next (ECast e' co) (SCastCong s)
    Done v -> castStep sig e co v de dco
progress sig (ECase e r alts) (TyCase de l _ _ ok) = case progress sig e de of
    Next e' s -> Next (ECase e' r alts) (SCaseScrut s)
    Done v -> caseStep e r alts v de l ok
progress sig (ECaseR i e co r alts) (TyCaseR de _ _ idx l _ ok) = case progress sig e de of
    Next e' s -> Next (ECaseR i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut s)
    Done v -> caseRStep i e co r alts v de idx l ok
progress _ (ELet _ e b) _ = Next (substE Zero (termRepl e) b) SLet
progress _ (EFix a e) _ = Next (substE Zero (termRepl (EFix a e)) e) SFix
progress _ (EAbsurd _ co) (TyAbsurd dco ap _) = absurdClosed co dco ap
progress _ (ETy _) d = case d of {}

-- | Canonical forms at an ordinary function type.
appStep ::
    forall sig a b.
    foreach (f :: Expr) (e :: Expr) ->
    Value f ->
    HasType sig [] f (TArr a b) ->
    Progress sig (EApp f e)
appStep (ELam _ body) e VLam _ = Next (substE Zero (termRepl e) body) SBeta
appStep (ELamR _ _) _ VLamR d = case d of {}
appStep (ETLam _ _) _ VTLam d = case d of {}
appStep (ECoLam _ _ _) _ VCoLam d = case d of {}
appStep (ECon _ _ _ _ _ _) _ VCon d = case d of {}

-- | Canonical forms at a dependent function type.
appStepR ::
    forall sig a b.
    foreach (f :: Expr) (e :: Expr) ->
    Value f ->
    HasType sig [] f (TPi a b) ->
    Progress sig (EApp f e)
appStepR (ELamR _ body) e VLamR _ = Next (substE Zero (termRepl e) body) SBetaR
appStepR (ELam _ _) _ VLam d = case d of {}
appStepR (ETLam _ _) _ VTLam d = case d of {}
appStepR (ECoLam _ _ _) _ VCoLam d = case d of {}
appStepR (ECon _ _ _ _ _ _) _ VCon d = case d of {}

-- | Canonical forms at a universal type.
tappStep ::
    forall sig k b.
    foreach (e :: Expr) (t :: Ty) ->
    Value e ->
    HasType sig [] e (TAll k b) ->
    Progress sig (ETApp e t)
tappStep (ETLam _ body) t VTLam _ = Next (substE Zero (typeRepl t) body) STBeta
tappStep (ELam _ _) _ VLam d = case d of {}
tappStep (ELamR _ _) _ VLamR d = case d of {}
tappStep (ECoLam _ _ _) _ VCoLam d = case d of {}
tappStep (ECon _ _ _ _ _ _) _ VCon d = case d of {}

-- | Canonical forms at a coercion function type.
coappStep ::
    forall sig t1 t2 b.
    foreach (f :: Expr) (co :: Co) ->
    Value f ->
    HasType sig [] f (TCoArr t1 t2 b) ->
    Progress sig (ECoApp f co)
coappStep (ECoLam _ _ body) co VCoLam _ = Next (substE Zero (coerRepl co) body) SCoBeta
coappStep (ELam _ _) _ VLam d = case d of {}
coappStep (ELamR _ _) _ VLamR d = case d of {}
coappStep (ETLam _ _) _ VTLam d = case d of {}
coappStep (ECon _ _ _ _ _ _) _ VCon d = case d of {}

{- | A cast of a value: a lambda loses the cast, and a constructor takes the
cast into its fields.
-}
castStep ::
    forall t1 t2.
    foreach (sig :: Sig) (v :: Expr) (co :: Co) ->
    Value v ->
    HasType sig [] v t1 ->
    CoHas sig [] co t1 t2 ->
    Progress sig (ECast v co)
castStep _ (ELam a b) _ VLam _ _ = Next (ELam a b) (SCastLam LVLam)
castStep _ (ELamR a b) _ VLamR _ _ = Next (ELamR a b) (SCastLam LVLamR)
castStep _ (ETLam k b) _ VTLam _ _ = Next (ETLam k b) (SCastLam LVTLam)
castStep _ (ECoLam t1 t2 b) _ VCoLam _ _ = Next (ECoLam t1 t2 b) (SCastLam LVCoLam)
castStep sig (ECon d j _ xs kos es) co VCon TyCon{} dco = case coEnds sig [] co dco of
    IsTy2 _ u2 -> case coEndsOk dco of
        CoEndsOk _ eq -> pushStep d j xs kos es co u2 eq (conOf (closedCon co dco))
castStep _ (EVar _) _ v _ _ = case v of {}
castStep _ (EApp _ _) _ v _ _ = case v of {}
castStep _ (ETApp _ _) _ v _ _ = case v of {}
castStep _ (ECoApp _ _) _ v _ _ = case v of {}
castStep _ (ECast _ _) _ v _ _ = case v of {}
castStep _ (ECase _ _ _) _ v _ _ = case v of {}
castStep _ (ECaseR _ _ _ _ _) _ v _ _ = case v of {}
castStep _ (ELet _ _ _) _ v _ _ = case v of {}
castStep _ (EFix _ _) _ v _ _ = case v of {}
castStep _ (ETy _) _ v _ _ = case v of {}
castStep _ (EAbsurd _ _) _ v _ _ = case v of {}

-- | The right type of a coercion from a datatype type is a datatype type.
type IsCon :: Nat -> Ty -> Type
data IsCon d t where
    IsCon :: IsCon d (TCon d ts)

-- | See 'IsCon'.
conOf :: JoinCon sig d ts t -> IsCon d t
conOf (JoinCon _) = IsCon

-- | The push of a cast into a constructor, at the computed right type.
pushStep ::
    forall sig ts.
    foreach (d :: Nat) (j :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (co :: Co) (u :: Ty) ->
    coRight sig co :~: Just u ->
    IsCon d u ->
    Progress sig (ECast (ECon d j ts xs kos es) co)
pushStep d j xs kos es co (TCon _ ts') eq IsCon =
    Next (ECon d j ts' xs (pushEqs j co xs Zero kos) (pushFields j co xs (eqOffset kos) es)) (SPush eq)
pushStep _ _ _ _ _ _ (TVar _) _ ic = case ic of {}
pushStep _ _ _ _ _ _ (TArr _ _) _ ic = case ic of {}
pushStep _ _ _ _ _ _ (TAll _ _) _ ic = case ic of {}
pushStep _ _ _ _ _ _ (TPi _ _) _ ic = case ic of {}
pushStep _ _ _ _ _ _ (TCoArr _ _ _) _ ic = case ic of {}
pushStep _ _ _ _ _ _ (TPro _ _ _) _ ic = case ic of {}
pushStep _ _ _ _ _ _ (TTm _) _ ic = case ic of {}

{- | Canonical forms at a datatype: an ordinary match takes the alternative
of the constructor.
-}
caseStep ::
    forall sig d ts ks cs g.
    foreach (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    Value e ->
    HasType sig g e (TCon d ts) ->
    Lookup sig d (MkDecl ks cs) ->
    AltsOk sig g alts cs ts r ->
    Progress sig (ECase e r alts)
caseStep (ECon _ _ _ xs kos es) _ alts VCon (TyCon l' lc _ _ _ _) l ok = case lookupUnique l l' of
    Refl -> case pickAlt alts ok lc of
        Picked alt la -> Next (applyArgs (applyCos (applyTys alt xs) kos) es) (SCase la)
caseStep (ELam _ _) _ _ VLam d _ _ = case d of {}
caseStep (ELamR _ _) _ _ VLamR d _ _ = case d of {}
caseStep (ETLam _ _) _ _ VTLam d _ _ = case d of {}
caseStep (ECoLam _ _ _) _ _ VCoLam d _ _ = case d of {}

{- | Canonical forms at an index datatype: a retained match takes the
alternative of the constructor.
-}
caseRStep ::
    forall sig d cs j0 g.
    foreach (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    Value e ->
    HasType sig g e (TCon d []) ->
    IdxDecl sig d ->
    Lookup sig d (MkDecl [] cs) ->
    AltsROk sig g alts cs i d j0 r ->
    Progress sig (ECaseR i e co r alts)
caseRStep i (ECon d j [] [] [] es) co r alts VCon (TyCon l' lc _ _ _ _) _ l ok = case lookupUnique l l' of
    Refl -> case pickAltR alts ok lc of
        Picked alt la -> Next (ECoApp (applyArgs alt es) co) (SCaseR la)
caseRStep _ (ECon _ _ (_ : _) _ _ _) _ _ _ VCon d _ _ _ = case d of {}
caseRStep _ (ECon _ _ [] (_ : _) _ _) _ _ _ VCon (TyCon l' lc _ kx _ _) idx l _ = case lookupUnique l l' of
    Refl -> case idxConsOf idx l of
        IdxConsOf _ ic -> case vanillaAt ic lc of
            IsVanilla -> case kx of {}
caseRStep _ (ECon _ _ [] [] (_ : _) _) _ _ _ VCon (TyCon l' lc _ _ deq _) idx l _ = case lookupUnique l l' of
    Refl -> case idxConsOf idx l of
        IdxConsOf _ ic -> case vanillaAt ic lc of
            IsVanilla -> case deq of {}
caseRStep _ (ELam _ _) _ _ _ VLam d _ _ _ = case d of {}
caseRStep _ (ELamR _ _) _ _ _ VLamR d _ _ _ = case d of {}
caseRStep _ (ETLam _ _) _ _ _ VTLam d _ _ _ = case d of {}
caseRStep _ (ECoLam _ _ _) _ _ _ VCoLam d _ _ _ = case d of {}
caseRStep _ (EVar _) _ _ _ v _ _ _ _ = case v of {}
caseRStep _ (EApp _ _) _ _ _ v _ _ _ _ = case v of {}
caseRStep _ (ETApp _ _) _ _ _ v _ _ _ _ = case v of {}
caseRStep _ (ECoApp _ _) _ _ _ v _ _ _ _ = case v of {}
caseRStep _ (ECast _ _) _ _ _ v _ _ _ _ = case v of {}
caseRStep _ (ECase _ _ _) _ _ _ v _ _ _ _ = case v of {}
caseRStep _ (ECaseR _ _ _ _ _) _ _ _ v _ _ _ _ = case v of {}
caseRStep _ (ELet _ _ _) _ _ _ v _ _ _ _ = case v of {}
caseRStep _ (EFix _ _) _ _ _ v _ _ _ _ = case v of {}
caseRStep _ (ETy _) _ _ _ v _ _ _ _ = case v of {}
caseRStep _ (EAbsurd _ _) _ _ _ v _ _ _ _ = case v of {}

-- | A vanilla constructor: no existentials and no equations.
type IsVanilla :: Con -> Type
data IsVanilla con where
    IsVanilla :: IsVanilla (MkCon [] [] fs)

-- | The constructors of an index datatype are vanilla.
vanillaAt :: IdxCons sig fl cs -> Lookup cs j con -> IsVanilla con
vanillaAt IdxConsNil lc = case lc of {}
vanillaAt (IdxConsCons _ _) Here = IsVanilla
vanillaAt (IdxConsCons _ ic) (There lc) = vanillaAt ic lc

{- | A closed 'EAbsurd' is not well typed: consistency. See Note [Omitted
alternatives] in "DHCore.Dep.Typing".
-}
absurdClosed :: foreach (co :: Co) -> CoHas sig [] co t1 t2 -> Apart t1 t2 -> a
absurdClosed co dco (ApartPro n) = case joinPro (complete co dco) of
    JoinPro _ -> neqIrrefl n

-- | No variable is different from itself.
neqIrrefl :: Neq i i -> a
neqIrrefl (NeqLt p) = ltIrrefl p
neqIrrefl (NeqGt p) = ltIrrefl p

-- | No variable is below itself.
ltIrrefl :: Lt i i -> a
ltIrrefl (LtSucc p) = ltIrrefl p

-- | An alternative at a known position.
data Picked (alts :: List Expr) (i :: Nat) where
    Picked :: foreach (alt :: Expr) -> Lookup alts i alt -> Picked alts i

-- | Find the alternative of constructor @i@ of an ordinary match.
pickAlt ::
    forall sig g cs ts r i fs.
    foreach (alts :: List Expr) ->
    AltsOk sig g alts cs ts r ->
    Lookup cs i fs ->
    Picked alts i
pickAlt [] AltsNil lc = case lc of {}
pickAlt (alt : _) (AltsCons _ _) Here = Picked alt Here
pickAlt (_ : alts) (AltsCons _ ok) (There lc) = case pickAlt alts ok lc of
    Picked a la -> Picked a (There la)

-- | Find the alternative of constructor @j@ of a retained match.
pickAltR ::
    forall sig g cs ix d j0 r j fs.
    foreach (alts :: List Expr) ->
    AltsROk sig g alts cs ix d j0 r ->
    Lookup cs j fs ->
    Picked alts j
pickAltR [] AltsRNil lc = case lc of {}
pickAltR (alt : _) (AltsRCons _ _) Here = Picked alt Here
pickAltR (_ : alts) (AltsRCons _ ok) (There lc) = case pickAltR alts ok lc of
    Picked a la -> Picked a (There la)
