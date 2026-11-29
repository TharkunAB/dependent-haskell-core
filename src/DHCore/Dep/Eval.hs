{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Call-by-name reduction and progress for the second kernel.

See Note [Reduction in index-disciplined Core].
-}
module DHCore.Dep.Eval (
    ReflectE (..),
    ReflectEs (..),
    reflectToE,
    Value (..),
    Step (..),
    StepsTo (..),
    Progress (..),
    progress,
) where

import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Reduction in index-disciplined Core]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The reduction is call by name, as in "DHCore.Eval", on closed expressions.
A beta step substitutes with 'substE' and the replacements of Note
[Substitution with three replacements] in "DHCore.Dep.Syntax": a retained
beta step puts the index form of the argument into the types; an ordinary
beta step, a @let@ and a @fix@ put 'junkTy' there, because an ordinary
variable does not occur in types.

A cast steps to its body: in a closed expression, its coercion relates two
equal types ('DHCore.Dep.Meta.coClosed'). A retained match on a constructor
tree applies the alternative to the fields and to the reflexive coercion of
the tree. The scrutinee of a retained match is an index term, so in a closed
expression it is already a constructor tree, and no rule reduces it.

The rules write 'junkTy' and 'junkCo' out, so that the indices contain no
top-level constant (repros/ConstantInRhsNotCertified).
-}

{- | @ReflectE e i@: @e@ is an index term with index form @i@ (without a
context).
-}
type ReflectE :: Expr -> Ty -> Type
data ReflectE e i where
    REVar :: ReflectE (EVar x) (TVar x)
    RECon :: ReflectEs es is -> ReflectE (ECon d j [] es) (TPro d j is)

-- | 'ReflectE' on each expression of a list.
type ReflectEs :: List Expr -> List Ty -> Type
data ReflectEs es is where
    RENil :: ReflectEs [] []
    RECons :: ReflectE e i -> ReflectEs es is -> ReflectEs (e : es) (i : is)

-- | Forget the context of an index term.
reflectToE :: Reflect g e i -> ReflectE e i
reflectToE (RVar _) = REVar
reflectToE (RCon rs) = RECon (reflectsToE rs)

-- | 'reflectToE' on each expression of a list.
reflectsToE :: Reflects g es is -> ReflectEs es is
reflectsToE RNil = RENil
reflectsToE (RCons r rs) = RECons (reflectToE r) (reflectsToE rs)

-- | Closed values.
type Value :: Expr -> Type
data Value e where
    VLam :: Value (ELam a b)
    VLamR :: Value (ELamR a b)
    VTLam :: Value (ETLam k b)
    VCoLam :: Value (ECoLam t1 t2 b)
    VCon :: Value (ECon d i ts es)

-- | One call-by-name step. See Note [Reduction in index-disciplined Core].
type Step :: Expr -> Expr -> Type
data Step e e' where
    SBeta :: Step (EApp (ELam a b) e) (substE Zero (TCon Zero []) (CoRefl (TCon Zero [])) e b)
    SBetaR :: ReflectE e i -> Step (EApp (ELamR a b) e) (substE Zero i (CoRefl (TCon Zero [])) e b)
    STBeta :: Step (ETApp (ETLam k b) t) (substE Zero t (CoRefl (TCon Zero [])) (EVar Zero) b)
    SCoBeta :: Step (ECoApp (ECoLam t1 t2 b) co) (substE Zero (TCon Zero []) co (EVar Zero) b)
    SCast :: Step (ECast e co) e
    SAppL :: Step f f' -> Step (EApp f e) (EApp f' e)
    STAppL :: Step e e' -> Step (ETApp e t) (ETApp e' t)
    SCoAppL :: Step f f' -> Step (ECoApp f co) (ECoApp f' co)
    SCase :: Lookup alts i alt -> Step (ECase (ECon d i ts es) r alts) (applyArgs alt es)
    SCaseScrut :: Step e e' -> Step (ECase e r alts) (ECase e' r alts)
    SCaseR ::
        Lookup alts j alt ->
        ReflectEs es is ->
        Step (ECaseR (ECon d j [] es) r alts) (ECoApp (applyArgs alt es) (CoRefl (TPro d j is)))
    SLet :: Step (ELet a e b) (substE Zero (TCon Zero []) (CoRefl (TCon Zero [])) e b)
    SFix :: Step (EFix a e) (substE Zero (TCon Zero []) (CoRefl (TCon Zero [])) (EFix a e) e)

-- | The reflexive and transitive closure of 'Step'.
type StepsTo :: Expr -> Expr -> Type
data StepsTo e e' where
    StepsRefl :: StepsTo e e
    StepsCons :: Step e e1 -> StepsTo e1 e2 -> StepsTo e e2

-- | A closed typed expression is a value or takes a step.
data Progress (e :: Expr) where
    Done :: Value e -> Progress e
    Next :: foreach (e' :: Expr) -> Step e e' -> Progress e

-- | Progress for closed well-typed expressions.
progress :: forall sig a. foreach (e :: Expr) -> HasType sig [] e a -> Progress e
progress (EVar _) (TyVar l) = case l of {}
progress (EVar _) (TyVarR l) = case l of {}
progress (ELam _ _) _ = Done VLam
progress (ELamR _ _) _ = Done VLamR
progress (ETLam _ _) _ = Done VTLam
progress (ECoLam _ _ _) _ = Done VCoLam
progress (ECon _ _ _ _) _ = Done VCon
progress (EApp f e) (TyApp df _) = case progress f df of
    Next f' s -> Next (EApp f' e) (SAppL s)
    Done v -> appStep f e v df
progress (EApp f e) (TyAppR df _ re) = case progress f df of
    Next f' s -> Next (EApp f' e) (SAppL s)
    Done v -> appStepR f e v df (reflectToE re)
progress (ETApp e t) (TyTApp de _) = case progress e de of
    Next e' s -> Next (ETApp e' t) (STAppL s)
    Done v -> tappStep e t v de
progress (ECoApp f co) (TyCoApp df _) = case progress f df of
    Next f' s -> Next (ECoApp f' co) (SCoAppL s)
    Done v -> coappStep f co v df
progress (ECast e _) _ = Next e SCast
progress (ECase e r alts) (TyCase de l _ _ ok) = case progress e de of
    Next e' s -> Next (ECase e' r alts) (SCaseScrut s)
    Done v -> caseStep e r alts v de l ok
progress (ECaseR e r alts) (TyCaseR de _ l re _ ok) = caseRStep e r alts de l re ok
progress (ELet _ e b) _ = Next (substE Zero (TCon Zero []) (CoRefl (TCon Zero [])) e b) SLet
progress (EFix a e) _ = Next (substE Zero (TCon Zero []) (CoRefl (TCon Zero [])) (EFix a e) e) SFix

-- | Canonical forms at an ordinary function type.
appStep ::
    forall sig a b.
    foreach (f :: Expr) (e :: Expr) ->
    Value f ->
    HasType sig [] f (TArr a b) ->
    Progress (EApp f e)
appStep (ELam _ body) e VLam _ = Next (substE Zero (TCon Zero []) (CoRefl (TCon Zero [])) e body) SBeta
appStep (ELamR _ _) _ VLamR d = case d of {}
appStep (ETLam _ _) _ VTLam d = case d of {}
appStep (ECoLam _ _ _) _ VCoLam d = case d of {}
appStep (ECon _ _ _ _) _ VCon d = case d of {}

-- | Canonical forms at a dependent function type.
appStepR ::
    forall sig a b i.
    foreach (f :: Expr) (e :: Expr) ->
    Value f ->
    HasType sig [] f (TPi a b) ->
    ReflectE e i ->
    Progress (EApp f e)
appStepR (ELamR _ body) e VLamR _ re = case reflectEVal e re of
    IsTy i -> Next (substE Zero i (CoRefl (TCon Zero [])) e body) (SBetaR re)
appStepR (ELam _ _) _ VLam d _ = case d of {}
appStepR (ETLam _ _) _ VTLam d _ = case d of {}
appStepR (ECoLam _ _ _) _ VCoLam d _ = case d of {}
appStepR (ECon _ _ _ _) _ VCon d _ = case d of {}

-- | Canonical forms at a universal type.
tappStep ::
    forall sig k b.
    foreach (e :: Expr) (t :: Ty) ->
    Value e ->
    HasType sig [] e (TAll k b) ->
    Progress (ETApp e t)
tappStep (ETLam _ body) t VTLam _ = Next (substE Zero t (CoRefl (TCon Zero [])) (EVar Zero) body) STBeta
tappStep (ELam _ _) _ VLam d = case d of {}
tappStep (ELamR _ _) _ VLamR d = case d of {}
tappStep (ECoLam _ _ _) _ VCoLam d = case d of {}
tappStep (ECon _ _ _ _) _ VCon d = case d of {}

-- | Canonical forms at a coercion function type.
coappStep ::
    forall sig t1 t2 b.
    foreach (f :: Expr) (co :: Co) ->
    Value f ->
    HasType sig [] f (TCoArr t1 t2 b) ->
    Progress (ECoApp f co)
coappStep (ECoLam _ _ body) co VCoLam _ = Next (substE Zero (TCon Zero []) co (EVar Zero) body) SCoBeta
coappStep (ELam _ _) _ VLam d = case d of {}
coappStep (ELamR _ _) _ VLamR d = case d of {}
coappStep (ETLam _ _) _ VTLam d = case d of {}
coappStep (ECon _ _ _ _) _ VCon d = case d of {}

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
    Progress (ECase e r alts)
caseStep (ECon _ _ _ es) _ alts VCon (TyCon l' lc _ _) l ok = case lookupUnique l l' of
    Refl -> case pickAlt alts ok lc of
        Picked alt la -> Next (applyArgs alt es) (SCase la)
caseStep (ELam _ _) _ _ VLam d _ _ = case d of {}
caseStep (ELamR _ _) _ _ VLamR d _ _ = case d of {}
caseStep (ETLam _ _) _ _ VTLam d _ _ = case d of {}
caseStep (ECoLam _ _ _) _ _ VCoLam d _ _ = case d of {}

{- | A retained match on a closed index term: the term is a constructor
tree, so the match takes the alternative of its constructor.
-}
caseRStep ::
    forall sig d cs i r0 j0 g.
    foreach (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    HasType sig g e (TCon d []) ->
    Lookup sig d (MkDecl [] cs) ->
    Reflect [] e i ->
    AltsROk sig g alts cs i d j0 r0 ->
    Progress (ECaseR e r alts)
caseRStep (ECon d j _ es) _ alts (TyCon l' lc _ _) l (RCon rs) ok = case lookupUnique l l' of
    Refl -> case pickAltR alts ok lc of
        Picked alt la -> case reflectEsVal es (reflectsToE rs) of
            IsTys is -> Next (ECoApp (applyArgs alt es) (CoRefl (TPro d j is))) (SCaseR la (reflectsToE rs))
caseRStep (EVar _) _ _ _ _ (RVar l) _ = case l of {}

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

-- | A position of a list holds at most one element.
lookupUnique :: Lookup xs i x -> Lookup xs i y -> x :~: y
lookupUnique Here Here = Refl
lookupUnique (There p) (There q) = lookupUnique p q

-- | A retained copy of an erased type.
type IsTy :: Ty -> Type
data IsTy t where
    IsTy :: foreach (u :: Ty) -> IsTy u

-- | A retained copy of an erased list of types.
type IsTys :: List Ty -> Type
data IsTys ts where
    IsTys :: foreach (us :: List Ty) -> IsTys us

-- | The index form of an index term, as a retained value.
reflectEVal :: foreach (e :: Expr) -> ReflectE e i -> IsTy i
reflectEVal (EVar x) REVar = IsTy (TVar x)
reflectEVal (ECon d j _ es) (RECon rs) = case reflectEsVal es rs of
    IsTys is -> IsTy (TPro d j is)

-- | 'reflectEVal' on each expression of a list.
reflectEsVal :: foreach (es :: List Expr) -> ReflectEs es is -> IsTys is
reflectEsVal [] RENil = IsTys []
reflectEsVal (e : es) (RECons r rs) = case reflectEVal e r of
    IsTy i -> case reflectEsVal es rs of
        IsTys is -> IsTys (i : is)
