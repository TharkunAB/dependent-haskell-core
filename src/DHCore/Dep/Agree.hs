{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The structure of the two types of a closed nominal coercion: datatype
types have the same datatype, function types have the same head, and index
forms stay index forms. See Note [Agreement of closed coercions].
-}
module DHCore.Dep.Agree (
    IdxForm (..),
    IdxForms (..),
    idxShift (..),
    Agree (..),
    AgreeArgs (..),
    reflectIdx (..),
    kindIdx (..),
    callIdxL (..),
    callIdxR (..),
    idxAt (..),
    envTysFromAppend (..),
    closedAgree (..),
    JoinCon (..),
    closedCon (..),
) where

import DHCore.Dep.Context (Got (..), IsTy (..), IsTy2 (..), IsTys (..), coEnds, conArgs, fieldVal, lookupVal, reflectFieldsOk)
import DHCore.Dep.Ends (pushEsOrd (..))
import DHCore.Dep.Meta (appendNil, appendSnoc)
import DHCore.Dep.Sig (NoTmTy (..), NoTmTys (..), envTys (..), envTysFrom (..), slotOrder (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Agreement of closed coercions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Pushing a closed nominal coercion into a constructor ('SPush') needs the
target of a coercion from a datatype type to be the same datatype
('closedCon'). 'Agree' is a structural invariant of closed nominal
coercions ('closedAgree'): function types agree structurally under their
binders, a datatype type agrees with the same datatype at agreeing
arguments, and a promoted constructor agrees with the same constructor at
agreeing arguments, or two index forms ('IdxForm') agree. Because
constructor slots are 'TTm'-free ('NoTmTy'), 'CField' preserves 'Agree'
by structural recursion ('agreeParams').

The constructor index of a promoted constructor needs the parallel rewrite
relation ('DHCore.Dep.Complete'), because a reduction can make a promoted
constructor from an expression.
-}

-- | The index forms: a variable, an expression, or a constructor tree of them.
type IdxForm :: Ty -> Type
data IdxForm t where
    IxVar :: IdxForm (TVar x)
    IxTm :: IdxForm (TTm e)
    IxPro :: IdxForms ts -> IdxForm (TPro d i ts)

-- | 'IdxForm' on each type of a list.
type IdxForms :: List Ty -> Type
data IdxForms ts where
    IxNil :: IdxForms []
    IxCons :: IdxForm t -> IdxForms ts -> IdxForms (t : ts)

-- | Shifting preserves index forms.
idxShift :: foreach (c :: Nat) -> IdxForm t -> IdxForm (shiftTy c t)
idxShift _ IxVar = IxVar
idxShift _ IxTm = IxTm
idxShift c (IxPro fs) = IxPro (idxShifts c fs)

-- | 'idxShift' on each type of a list.
idxShifts :: foreach (c :: Nat) -> IdxForms ts -> IdxForms (shiftTys c ts)
idxShifts _ IxNil = IxNil
idxShifts c (IxCons f fs) = IxCons (idxShift c f) (idxShifts c fs)

-- | The invariant of closed coercions. See Note [Agreement of closed coercions].
type Agree :: Ty -> Ty -> Type
data Agree t1 t2 where
    AgArr :: Agree a1 a2 -> Agree b1 b2 -> Agree (TArr a1 b1) (TArr a2 b2)
    AgAll :: Agree b1 b2 -> Agree (TAll k b1) (TAll k b2)
    AgPi :: Agree a1 a2 -> Agree b1 b2 -> Agree (TPi a1 b1) (TPi a2 b2)
    AgCoArr :: Agree t1 u1 -> Agree t2 u2 -> Agree b1 b2 -> Agree (TCoArr t1 t2 b1) (TCoArr u1 u2 b2)
    AgCon :: AgreeArgs ts1 ts2 -> Agree (TCon d ts1) (TCon d ts2)
    AgPro :: AgreeArgs ts1 ts2 -> Agree (TPro d i ts1) (TPro d i ts2)
    AgIdx :: IdxForm t1 -> IdxForm t2 -> Agree t1 t2

-- | 'Agree' on each type of a list.
type AgreeArgs :: List Ty -> List Ty -> Type
data AgreeArgs ts1 ts2 where
    AgNil :: AgreeArgs [] []
    AgCons :: Agree t1 t2 -> AgreeArgs ts1 ts2 -> AgreeArgs (t1 : ts1) (t2 : ts2)

-- | Every type agrees with itself.
agreeRefl :: foreach (t :: Ty) -> Agree t t
agreeRefl (TVar _) = AgIdx IxVar IxVar
agreeRefl (TArr a b) = AgArr (agreeRefl a) (agreeRefl b)
agreeRefl (TAll _ b) = AgAll (agreeRefl b)
agreeRefl (TPi a b) = AgPi (agreeRefl a) (agreeRefl b)
agreeRefl (TCoArr t1 t2 b) = AgCoArr (agreeRefl t1) (agreeRefl t2) (agreeRefl b)
agreeRefl (TCon _ ts) = AgCon (agreeRefls ts)
agreeRefl (TPro _ _ ts) = AgPro (agreeRefls ts)
agreeRefl (TTm _) = AgIdx IxTm IxTm

-- | 'agreeRefl' on each type of a list.
agreeRefls :: foreach (ts :: List Ty) -> AgreeArgs ts ts
agreeRefls [] = AgNil
agreeRefls (t : ts) = AgCons (agreeRefl t) (agreeRefls ts)

-- | Agreement is symmetric.
agreeSym :: Agree t1 t2 -> Agree t2 t1
agreeSym (AgArr a b) = AgArr (agreeSym a) (agreeSym b)
agreeSym (AgAll b) = AgAll (agreeSym b)
agreeSym (AgPi a b) = AgPi (agreeSym a) (agreeSym b)
agreeSym (AgCoArr u v b) = AgCoArr (agreeSym u) (agreeSym v) (agreeSym b)
agreeSym (AgCon as) = AgCon (agreeSyms as)
agreeSym (AgPro as) = AgPro (agreeSyms as)
agreeSym (AgIdx f1 f2) = AgIdx f2 f1

-- | 'agreeSym' on each type of a list.
agreeSyms :: AgreeArgs ts1 ts2 -> AgreeArgs ts2 ts1
agreeSyms AgNil = AgNil
agreeSyms (AgCons a as) = AgCons (agreeSym a) (agreeSyms as)

-- | A type that agrees with an index form is an index form.
idxFrom :: Agree t1 t2 -> IdxForm t2 -> IdxForm t1
idxFrom (AgArr _ _) f = case f of {}
idxFrom (AgAll _) f = case f of {}
idxFrom (AgPi _ _) f = case f of {}
idxFrom (AgCoArr _ _ _) f = case f of {}
idxFrom (AgCon _) f = case f of {}
idxFrom (AgPro as) (IxPro fs) = IxPro (idxFroms as fs)
idxFrom (AgIdx f1 _) _ = f1

-- | 'idxFrom' on each type of a list.
idxFroms :: AgreeArgs ts1 ts2 -> IdxForms ts2 -> IdxForms ts1
idxFroms AgNil IxNil = IxNil
idxFroms (AgCons a as) (IxCons f fs) = IxCons (idxFrom a f) (idxFroms as fs)

-- | Agreement is transitive.
agreeTrans :: Agree t1 t2 -> Agree t2 t3 -> Agree t1 t3
agreeTrans (AgArr a1 b1) (AgArr a2 b2) = AgArr (agreeTrans a1 a2) (agreeTrans b1 b2)
agreeTrans (AgAll b1) (AgAll b2) = AgAll (agreeTrans b1 b2)
agreeTrans (AgPi a1 b1) (AgPi a2 b2) = AgPi (agreeTrans a1 a2) (agreeTrans b1 b2)
agreeTrans (AgCoArr u1 v1 b1) (AgCoArr u2 v2 b2) = AgCoArr (agreeTrans u1 u2) (agreeTrans v1 v2) (agreeTrans b1 b2)
agreeTrans (AgCon as) (AgCon bs) = AgCon (agreeTranss as bs)
agreeTrans (AgPro as) (AgPro bs) = AgPro (agreeTranss as bs)
agreeTrans (AgPro as) (AgIdx f2 f3) = AgIdx (idxFrom (AgPro as) f2) f3
agreeTrans (AgIdx f1 f2) (AgPro bs) = AgIdx f1 (idxFrom (agreeSym (AgPro bs)) f2)
agreeTrans (AgIdx f1 _) (AgIdx _ f3) = AgIdx f1 f3
agreeTrans (AgArr _ _) (AgIdx f _) = case f of {}
agreeTrans (AgIdx _ f) (AgArr _ _) = case f of {}
agreeTrans (AgAll _) (AgIdx f _) = case f of {}
agreeTrans (AgIdx _ f) (AgAll _) = case f of {}
agreeTrans (AgPi _ _) (AgIdx f _) = case f of {}
agreeTrans (AgIdx _ f) (AgPi _ _) = case f of {}
agreeTrans (AgCoArr _ _ _) (AgIdx f _) = case f of {}
agreeTrans (AgIdx _ f) (AgCoArr _ _ _) = case f of {}
agreeTrans (AgCon _) (AgIdx f _) = case f of {}
agreeTrans (AgIdx _ f) (AgCon _) = case f of {}

-- | 'agreeTrans' on each type of a list.
agreeTranss :: AgreeArgs ts1 ts2 -> AgreeArgs ts2 ts3 -> AgreeArgs ts1 ts3
agreeTranss AgNil AgNil = AgNil
agreeTranss (AgCons a as) (AgCons b bs) = AgCons (agreeTrans a b) (agreeTranss as bs)

-- | The type form of a typed expression is an index form.
reflectIdx :: foreach (e :: Expr) -> HasType sig g e a -> IdxForm (reflect e)
reflectIdx (EVar _) _ = IxVar
reflectIdx (ECon d i ts _ xs kos es) (TyCon _ _ _ slotsOk) = reflectIdxCon d i ts xs kos es slotsOk
reflectIdx (ELam _ _) _ = IxTm
reflectIdx (ELamR _ _) _ = IxTm
reflectIdx (EApp _ _) _ = IxTm
reflectIdx (ETLam _ _) _ = IxTm
reflectIdx (ETApp _ _) _ = IxTm
reflectIdx (ECoLam _ _ _) _ = IxTm
reflectIdx (ECoApp _ _) _ = IxTm
reflectIdx (ECast _ _) _ = IxTm
reflectIdx (ECastR _ _) _ = IxTm
reflectIdx (ECase _ _ _) _ = IxTm
reflectIdx (ECaseR _ _ _ _ _) _ = IxTm
reflectIdx (ELet _ _ _) _ = IxTm
reflectIdx (EFix _ _) _ = IxTm
reflectIdx (ETy _) d = case d of {}
reflectIdx (EAbsurd _ _) _ = IxTm

-- | 'reflectIdx' for a constructor.
reflectIdxCon ::
    foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    IdxForm (reflectCon d i ts (slotOrder slots) xs kos es)
reflectIdxCon _ _ [] [] [] es ok = case reflectFieldsOk ok of
    Refl -> IxPro (reflectIdxSlots es ok)
reflectIdxCon _ _ (_ : _) _ _ _ _ = IxTm
reflectIdxCon _ _ [] (_ : _) _ _ _ = IxTm
reflectIdxCon _ _ [] [] (_ : _) _ _ = IxTm

-- | 'reflectIdx' on the fields of a vanilla constructor.
reflectIdxSlots :: foreach (es :: List Expr) -> SlotsOk sig g slots [] [] es env -> IdxForms (reflects es)
reflectIdxSlots [] SlotsNil = IxNil
reflectIdxSlots (e : es) (SlotsField d ds) = IxCons (reflectIdx e d) (reflectIdxSlots es ds)
reflectIdxSlots (e : es) (SlotsFieldR d ds) = IxCons (reflectIdx e d) (reflectIdxSlots es ds)

-- | The two types of a closed coercion agree. See Note [Agreement of closed coercions].
closedAgree :: foreach (sig :: Sig) (co :: Co) -> CoHas sig [] co t1 t2 -> Agree t1 t2
closedAgree sig (CoRefl t) CRefl = agreeRefl t
closedAgree sig (CoSym co) (CSym c) = agreeSym (closedAgree sig co c)
closedAgree sig (CoTrans c1 c2) (CTrans d1 d2) = agreeTrans (closedAgree sig c1 d1) (closedAgree sig c2 d2)
closedAgree sig (CoVar _) (CVar l) = case l of {}
closedAgree sig (CoCon _ kos) (CCon cs) = AgCon (closedAgrees sig kos cs)
closedAgree sig (CoPro _ _ kos) (CPro cs) = AgPro (closedAgrees sig kos cs)
closedAgree sig (CoStep _ e') (CStep _ de') = AgIdx IxTm (reflectIdx e' de')
closedAgree sig (CoNth k co) (CNthCon c l1 l2) = case closedAgree sig co c of
    AgCon as -> agreeAt as l1 l2
    AgIdx f _ -> case f of {}
closedAgree sig (CoNth k co) (CNthPro c l1 l2) = case closedAgree sig co c of
    AgPro as -> agreeAt as l1 l2
    AgIdx (IxPro fs1) (IxPro fs2) -> AgIdx (idxAt fs1 l1) (idxAt fs2 l2)
closedAgree sig (CoCall f []) (CCall CoArgsNil) = agreeRefl (reflect f)
closedAgree sig (CoCall f (_ : _)) (CCall (CoArgsCons c cs)) = callAgree @f c cs
closedAgree sig (CoField j _ xs kos es co) (CField c ld lc lf nt ok) = case closedAgree sig co c of
    AgCon as -> case coEnds sig [] co c of
        IsTy2 u1 u2 -> case conArgs (IsTy u1) of
            IsTys ts1 -> case conArgs (IsTy u2) of
                IsTys ts2 -> case fieldVal sig ld lc lf of
                    IsTy f -> case lookupVal sig ld of
                        Got decl Refl -> case decl of
                            MkDecl _ cs' -> case lookupVal cs' lc of
                                Got con Refl -> case con of
                                    MkCon slots -> case envTysFromAppend ts1 slots xs es of
                                        Refl -> case envTysFromAppend ts2 slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es) of
                                            Refl -> agreeParams f nt (agreeEnvTys j co xs Zero kos es es ok as)
    AgIdx f _ -> case f of {}
closedAgree _ (CoFieldR _ _ _ _ _ _) (CFieldR _ _ _ _ _ _ k1 k2) = AgIdx (kindIdx k1) (kindIdx k2)
closedAgree _ (CoCoArrL _) (CCoArrL _ k1 k2) = AgIdx (kindIdx k1) (kindIdx k2)
closedAgree _ (CoCoArrR _) (CCoArrR _ k1 k2) = AgIdx (kindIdx k1) (kindIdx k2)

-- | A type of an index kind is an index form.
kindIdx :: HasKind sig g t (KIdx d) -> IdxForm t
kindIdx (KVarT _) = IxVar
kindIdx (KVarTR _) = IxVar
kindIdx (KVarR _ _) = IxVar
kindIdx (KVarO _ _) = IxVar
kindIdx (KPro _ _ _ _ kfs) = IxPro (kfieldsIdx kfs)
kindIdx (KTm _ _ _) = IxTm

-- | 'kindIdx' on the index terms of a promoted constructor.
kfieldsIdx :: KFields sig g ts fs -> IdxForms ts
kfieldsIdx KFieldsNil = IxNil
kfieldsIdx (KFieldsCons k kfs) = IxCons (kindIdx k) (kfieldsIdx kfs)

-- | Two calls with at least one argument are index forms.
callAgree ::
    forall f t1 t2 sig g k ks ts1 ts2.
    CoHas sig g k t1 t2 ->
    CoArgs sig g ks ts1 ts2 ->
    Agree (reflect (applyArgs f (unreflects (t1 : ts1)))) (reflect (applyArgs f (unreflects (t2 : ts2))))
callAgree _ cs = AgIdx (callIdxL @f @(unreflect t1) cs) (callIdxR @f @(unreflect t2) cs)

-- | A call with at least one argument, at the left types of coercions, is an expression form.
callIdxL :: forall f e sig g ks ts1 ts2. CoArgs sig g ks ts1 ts2 -> IdxForm (reflect (applyArgs (EApp f e) (unreflects ts1)))
callIdxL CoArgsNil = IxTm
callIdxL (CoArgsCons (_ :: CoHas sig g k u1 u2) cs) = callIdxL @(EApp f e) @(unreflect u1) cs

-- | See 'callIdxL', at the right types.
callIdxR :: forall f e sig g ks ts1 ts2. CoArgs sig g ks ts1 ts2 -> IdxForm (reflect (applyArgs (EApp f e) (unreflects ts2)))
callIdxR CoArgsNil = IxTm
callIdxR (CoArgsCons (_ :: CoHas sig g k u1 u2) cs) = callIdxR @(EApp f e) @(unreflect u2) cs

-- | 'closedAgree' on each coercion of a list.
closedAgrees :: foreach (sig :: Sig) (kos :: List Co) -> CoArgs sig [] kos ts1 ts2 -> AgreeArgs ts1 ts2
closedAgrees sig [] CoArgsNil = AgNil
closedAgrees sig (co : kos) (CoArgsCons c cs) = AgCons (closedAgree sig co c) (closedAgrees sig kos cs)

-- | The types at a position of two agreeing lists agree.
agreeAt :: AgreeArgs ts1 ts2 -> Lookup ts1 k t1 -> Lookup ts2 k t2 -> Agree t1 t2
agreeAt (AgCons a _) Here Here = a
agreeAt AgNil l _ = case l of {}
agreeAt (AgCons _ as) (There l1) (There l2) = agreeAt as l1 l2

-- | The type at a position of a list of index forms is an index form.
idxAt :: IdxForms ts -> Lookup ts k t -> IdxForm t
idxAt (IxCons f _) Here = f
idxAt IxNil l = case l of {}
idxAt (IxCons _ fs) (There l) = idxAt fs l

-- | A kinded type agrees with itself.
kindRefl :: HasKind sig g t k -> Agree t t
kindRefl (KVarT _) = AgIdx IxVar IxVar
kindRefl (KVarTR _) = AgIdx IxVar IxVar
kindRefl (KVarR _ _) = AgIdx IxVar IxVar
kindRefl (KVarO _ _) = AgIdx IxVar IxVar
kindRefl (KArr ka kb) = AgArr (kindRefl ka) (kindRefl kb)
kindRefl (KAll _ kb) = AgAll (kindRefl kb)
kindRefl (KPi ka kb) = AgPi (kindRefl ka) (kindRefl kb)
kindRefl (KCoArr k1 k2 kb) = AgCoArr (kindRefl k1) (kindRefl k2) (kindRefl kb)
kindRefl (KCon _ ka) = AgCon (kindRefls ka)
kindRefl (KNew _ ka) = AgCon (kindRefls ka)
kindRefl (KPro _ _ _ _ kf) = AgPro (kindReflFields kf)
kindRefl (KTm _ _ _) = AgIdx IxTm IxTm

-- | 'kindRefl' on the arguments of a datatype.
kindRefls :: KArgs sig g ts ks -> AgreeArgs ts ts
kindRefls KArgsNil = AgNil
kindRefls (KArgsCons k ka) = AgCons (kindRefl k) (kindRefls ka)

-- | 'kindRefl' on the index terms of a promoted constructor.
kindReflFields :: KFields sig g ts fs -> AgreeArgs ts ts
kindReflFields KFieldsNil = AgNil
kindReflFields (KFieldsCons k kf) = AgCons (kindRefl k) (kindReflFields kf)

-- | Agreeing lists, with agreeing types at the end, agree.
agreeSnoc :: AgreeArgs ts1 ts2 -> Agree t1 t2 -> AgreeArgs (snocTy ts1 t1) (snocTy ts2 t2)
agreeSnoc AgNil a = AgCons a AgNil
agreeSnoc (AgCons a as) a' = AgCons a (agreeSnoc as a')

{- | The entries that a telescope adds at the end of a list, as an append.
See 'envTysFrom' in "DHCore.Dep.Sig".
-}
envTysFromAppend ::
    foreach (env :: List Ty) (slots :: List Slot) (xs :: List Ty) (es :: List Expr) ->
    envTysFrom env slots xs es :~: appendTys env (envTys slots xs es)
envTysFromAppend env [] _ _ = case appendNil env of
    Refl -> Refl
envTysFromAppend env (SEx _ : slots) (x : xs) es = case envTysFromAppend (snocTy env x) slots xs es of
    Refl -> case appendSnoc env x (envTys slots xs es) of
        Refl -> Refl
envTysFromAppend env (SEx _ : _) [] _ = case appendNil env of
    Refl -> Refl
envTysFromAppend env (SEq _ : slots) xs es = envTysFromAppend env slots xs es
envTysFromAppend env (SRField _ : slots) xs (e : es) = case envTysFromAppend (snocTy env (reflect e)) slots xs es of
    Refl -> case appendSnoc env (reflect e) (envTys slots xs es) of
        Refl -> Refl
envTysFromAppend env (SRField _ : _) _ [] = case appendNil env of
    Refl -> Refl
envTysFromAppend env (SField _ : slots) xs (_ : es) = envTysFromAppend env slots xs es
envTysFromAppend env (SField _ : _) _ [] = case appendNil env of
    Refl -> Refl

{- | The arguments of a slot type agree before and after the push. The
environment entries of a telescope before the push agree with the entries
at the pushed fields: an existential entry does not change, and a retained
entry agrees with the cast of its field by its form ('reflectIdx'). The
lists @xs0@, @kos0@ and @es0@ are the full lists of the 'CoField' terms of
the push.
-}
agreeEnvTys ::
    foreach (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (es :: List Expr) ->
    SlotsOk sig [] slots xs kos es env ->
    AgreeArgs env env2 ->
    AgreeArgs (envTysFrom env slots xs es) (envTysFrom env2 slots xs (pushEsOrd (slotOrder slots) j co xs0 k kos es kos0 es0))
agreeEnvTys _ _ _ _ _ _ [] SlotsNil as = as
agreeEnvTys j co xs0 k kos0 es0 es (SlotsEx kx rest) as = agreeEnvTys j co xs0 k kos0 es0 es rest (agreeSnoc as (kindRefl kx))
agreeEnvTys j co xs0 k kos0 es0 es (SlotsEq _ rest) as = agreeEnvTys j co xs0 (Succ (Succ k)) kos0 es0 es rest as
agreeEnvTys j co xs0 k kos0 es0 (_ : es) (SlotsField _ rest) as = agreeEnvTys j co xs0 (Succ k) kos0 es0 es rest as
agreeEnvTys j co xs0 k kos0 es0 (e : es) (SlotsFieldR de rest) as = agreeEnvTys j co xs0 (Succ k) kos0 es0 es rest (agreeSnoc as (agreeCastTm e (CoField j k xs0 kos0 es0 co) (reflectIdx e de)))

-- | A retained entry agrees with the cast of its field, by its form.
agreeCastTm :: foreach (e :: Expr) (c :: Co) -> IdxForm (reflect e) -> Agree (reflect e) (reflect (ECast e c))
agreeCastTm _ _ f = AgIdx f IxTm

-- | Shifting preserves agreement.
agreeShift :: foreach (c :: Nat) -> Agree t1 t2 -> Agree (shiftTy c t1) (shiftTy c t2)
agreeShift c (AgArr a b) = AgArr (agreeShift c a) (agreeShift c b)
agreeShift c (AgAll b) = AgAll (agreeShift (Succ c) b)
agreeShift c (AgPi a b) = AgPi (agreeShift c a) (agreeShift (Succ c) b)
agreeShift c (AgCoArr u v b) = AgCoArr (agreeShift c u) (agreeShift c v) (agreeShift (Succ c) b)
agreeShift c (AgCon as) = AgCon (agreeArgsShift c as)
agreeShift c (AgPro as) = AgPro (agreeArgsShift c as)
agreeShift c (AgIdx f1 f2) = AgIdx (idxShift c f1) (idxShift c f2)

-- | 'agreeShift' on each pair of a list.
agreeArgsShift :: foreach (c :: Nat) -> AgreeArgs ts1 ts2 -> AgreeArgs (shiftTys c ts1) (shiftTys c ts2)
agreeArgsShift _ AgNil = AgNil
agreeArgsShift c (AgCons a as) = AgCons (agreeShift c a) (agreeArgsShift c as)

-- | A 'TTm'-free slot type at agreeing arguments gives agreeing types.
agreeParams :: foreach (f :: Ty) -> NoTmTy f -> AgreeArgs ts1 ts2 -> Agree (substParams ts1 f) (substParams ts2 f)
agreeParams (TVar p) NoTmVar as = agreeNth p as
agreeParams (TArr a b) (NoTmArr na nb) as = AgArr (agreeParams a na as) (agreeParams b nb as)
agreeParams (TAll _ b) (NoTmAll nb) as = AgAll (agreeParams b nb (AgCons (agreeRefl (TVar Zero)) (agreeArgsShift Zero as)))
agreeParams (TPi a b) (NoTmPi na nb) as =
    AgPi (agreeParams a na as) (agreeParams b nb (AgCons (agreeRefl (TVar Zero)) (agreeArgsShift Zero as)))
agreeParams (TCoArr t1 t2 b) (NoTmCoArr n1 n2 nb) as =
    AgCoArr
        (agreeParams t1 n1 as)
        (agreeParams t2 n2 as)
        (agreeParams b nb (AgCons (agreeRefl (TVar Zero)) (agreeArgsShift Zero as)))
agreeParams (TCon _ us) (NoTmCon nus) as = AgCon (agreeParamsList us nus as)
agreeParams (TPro _ _ us) (NoTmPro nus) as = AgPro (agreeParamsList us nus as)

-- | 'agreeParams' on each type of a list.
agreeParamsList :: foreach (us :: List Ty) -> NoTmTys us -> AgreeArgs ts1 ts2 -> AgreeArgs (substParamsList ts1 us) (substParamsList ts2 us)
agreeParamsList [] NoTmNil _ = AgNil
agreeParamsList (u : us) (NoTmCons nu nus) as = AgCons (agreeParams u nu as) (agreeParamsList us nus as)

-- | The types at a position of two agreeing lists agree, also out of range.
agreeNth :: foreach (p :: Nat) -> AgreeArgs ts1 ts2 -> Agree (nthTy ts1 p) (nthTy ts2 p)
agreeNth p as = case as of
    AgNil -> AgCon AgNil
    AgCons a rest -> case p of
        Zero -> a
        Succ q -> agreeNth q rest

-- | The result of 'closedCon': the same datatype, with agreeing arguments.
type JoinCon :: Nat -> List Ty -> Ty -> Type
data JoinCon d ts1 t2 where
    JoinCon :: AgreeArgs ts1 ts2 -> JoinCon d ts1 (TCon d ts2)

{- | Consistency for datatype types: a closed coercion from a datatype type
relates it to the same datatype.
-}
closedCon :: foreach (sig :: Sig) (co :: Co) -> CoHas sig [] co (TCon d ts1) t2 -> JoinCon d ts1 t2
closedCon sig co c = case closedAgree sig co c of
    AgCon as -> JoinCon as
    AgIdx f _ -> case f of {}
