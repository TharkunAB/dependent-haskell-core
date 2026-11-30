{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | The structure of the two types of a closed coercion: function types are
equal, and datatype types have the same datatype. See Note [Agreement of
closed coercions].
-}
module DHCore.Dep.Agree (
    Rigid (..),
    IdxForm (..),
    IdxForms (..),
    Agree (..),
    AgreeArgs (..),
    reflectIdx (..),
    closedAgree (..),
    JoinCon (..),
    closedFun (..),
    closedCon (..),
) where

import DHCore.Dep.Context (reflectFieldsOk)
import DHCore.Dep.Sig (FoField (..), FoFields (..), slotOrder)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Agreement of closed coercions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The cast of a lambda value steps to the value ('SCastLam'), so preservation
needs the two types of a closed coercion between function types to be
equal ('closedFun'). Pico has push rules for functions instead
(@S_PushRel@, section 5.7), so its consistency lemma gives only compatible
types (Lemma C.74), and the parallel rewrite relation has congruences under
function types (@R_Pi@). So the kernel has its own invariant 'Agree' for
closed coercions ('closedAgree'): a rigid type (a function type) agrees
only with itself, a datatype type agrees with the same datatype at
agreeing arguments, and a promoted constructor agrees with the same
constructor at agreeing arguments, or two index forms ('IdxForm') agree.
No coercion form relates a function type to another type, so the
invariant holds by induction on the derivation.

The constructor index of a promoted constructor needs the parallel rewrite
relation ('DHCore.Dep.Complete'), because a reduction can make a promoted
constructor from an expression.
-}

-- | The function types. See Note [Agreement of closed coercions].
type Rigid :: Ty -> Type
data Rigid t where
    RigArr :: Rigid (TArr a b)
    RigAll :: Rigid (TAll k b)
    RigPi :: Rigid (TPi a b)
    RigCoArr :: Rigid (TCoArr t1 t2 b)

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

-- | The invariant of closed coercions. See Note [Agreement of closed coercions].
type Agree :: Ty -> Ty -> Type
data Agree t1 t2 where
    AgRigid :: Rigid t -> Agree t t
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
agreeRefl (TArr _ _) = AgRigid RigArr
agreeRefl (TAll _ _) = AgRigid RigAll
agreeRefl (TPi _ _) = AgRigid RigPi
agreeRefl (TCoArr _ _ _) = AgRigid RigCoArr
agreeRefl (TCon _ ts) = AgCon (agreeRefls ts)
agreeRefl (TPro _ _ ts) = AgPro (agreeRefls ts)
agreeRefl (TTm _) = AgIdx IxTm IxTm

-- | 'agreeRefl' on each type of a list.
agreeRefls :: foreach (ts :: List Ty) -> AgreeArgs ts ts
agreeRefls [] = AgNil
agreeRefls (t : ts) = AgCons (agreeRefl t) (agreeRefls ts)

-- | Agreement is symmetric.
agreeSym :: Agree t1 t2 -> Agree t2 t1
agreeSym (AgRigid r) = AgRigid r
agreeSym (AgCon as) = AgCon (agreeSyms as)
agreeSym (AgPro as) = AgPro (agreeSyms as)
agreeSym (AgIdx f1 f2) = AgIdx f2 f1

-- | 'agreeSym' on each type of a list.
agreeSyms :: AgreeArgs ts1 ts2 -> AgreeArgs ts2 ts1
agreeSyms AgNil = AgNil
agreeSyms (AgCons a as) = AgCons (agreeSym a) (agreeSyms as)

-- | A type that agrees with an index form is an index form.
idxFrom :: Agree t1 t2 -> IdxForm t2 -> IdxForm t1
idxFrom (AgRigid _) f = f
idxFrom (AgCon _) f = case f of {}
idxFrom (AgPro as) (IxPro fs) = IxPro (idxFroms as fs)
idxFrom (AgIdx f1 _) _ = f1

-- | 'idxFrom' on each type of a list.
idxFroms :: AgreeArgs ts1 ts2 -> IdxForms ts2 -> IdxForms ts1
idxFroms AgNil IxNil = IxNil
idxFroms (AgCons a as) (IxCons f fs) = IxCons (idxFrom a f) (idxFroms as fs)

-- | Agreement is transitive.
agreeTrans :: Agree t1 t2 -> Agree t2 t3 -> Agree t1 t3
agreeTrans (AgRigid _) b = b
agreeTrans a (AgRigid _) = a
agreeTrans (AgCon as) (AgCon bs) = AgCon (agreeTranss as bs)
agreeTrans (AgPro as) (AgPro bs) = AgPro (agreeTranss as bs)
agreeTrans (AgPro as) (AgIdx f2 f3) = AgIdx (idxFrom (AgPro as) f2) f3
agreeTrans (AgIdx f1 f2) (AgPro bs) = AgIdx f1 (idxFrom (agreeSym (AgPro bs)) f2)
agreeTrans (AgIdx f1 _) (AgIdx _ f3) = AgIdx f1 f3
agreeTrans (AgCon _) (AgIdx f _) = case f of {}
agreeTrans (AgIdx _ f) (AgCon _) = case f of {}

-- | 'agreeTrans' on each type of a list.
agreeTranss :: AgreeArgs ts1 ts2 -> AgreeArgs ts2 ts3 -> AgreeArgs ts1 ts3
agreeTranss AgNil AgNil = AgNil
agreeTranss (AgCons a as) (AgCons b bs) = AgCons (agreeTrans a b) (agreeTranss as bs)

-- | The type form of a typed expression is an index form.
reflectIdx :: foreach (e :: Expr) -> HasType sig g e a -> IdxForm (reflect e)
reflectIdx (EVar _) _ = IxVar
reflectIdx (ECon d i ts ord xs kos es) (TyCon _ _ _ slotsOk) = reflectIdxCon d i ts ord xs kos es slotsOk Refl
reflectIdx (ELam _ _) _ = IxTm
reflectIdx (ELamR _ _) _ = IxTm
reflectIdx (EApp _ _) _ = IxTm
reflectIdx (ETLam _ _) _ = IxTm
reflectIdx (ETApp _ _) _ = IxTm
reflectIdx (ECoLam _ _ _) _ = IxTm
reflectIdx (ECoApp _ _) _ = IxTm
reflectIdx (ECast _ _) _ = IxTm
reflectIdx (ECase _ _ _) _ = IxTm
reflectIdx (ECaseR _ _ _ _ _) _ = IxTm
reflectIdx (ELet _ _ _) _ = IxTm
reflectIdx (EFix _ _) _ = IxTm
reflectIdx (ETy _) d = case d of {}
reflectIdx (EAbsurd _ _) _ = IxTm

-- | 'reflectIdx' for a constructor.
reflectIdxCon ::
    foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    ord :~: slotOrder slots ->
    IdxForm (reflectCon d i ts ord xs kos es)
reflectIdxCon _ _ [] ord [] [] es ok eq = case reflectFieldsOk ord es ok eq of
    Refl -> IxPro (reflectIdxSlots es ok)
reflectIdxCon _ _ (_ : _) _ _ _ _ _ _ = IxTm
reflectIdxCon _ _ [] _ (_ : _) _ _ _ _ = IxTm
reflectIdxCon _ _ [] _ [] (_ : _) _ _ _ = IxTm

-- | 'reflectIdx' on the fields of a vanilla constructor.
reflectIdxSlots :: foreach (es :: List Expr) -> SlotsOk sig g slots [] [] es env -> IdxForms (reflects es)
reflectIdxSlots [] SlotsNil = IxNil
reflectIdxSlots (e : es) (SlotsField d ds) = IxCons (reflectIdx e d) (reflectIdxSlots es ds)

-- | The two types of a closed coercion agree. See Note [Agreement of closed coercions].
closedAgree :: foreach (co :: Co) -> CoHas sig [] co t1 t2 -> Agree t1 t2
closedAgree (CoRefl t) CRefl = agreeRefl t
closedAgree (CoSym co) (CSym c) = agreeSym (closedAgree co c)
closedAgree (CoTrans c1 c2) (CTrans d1 d2) = agreeTrans (closedAgree c1 d1) (closedAgree c2 d2)
closedAgree (CoVar _) (CVar l) = case l of {}
closedAgree (CoCon _ kos) (CCon cs) = AgCon (closedAgrees kos cs)
closedAgree (CoPro _ _ kos) (CPro cs) = AgPro (closedAgrees kos cs)
closedAgree (CoStep _ e') (CStep _ de') = AgIdx IxTm (reflectIdx e' de')
closedAgree (CoNth k co) (CNthCon c l1 l2) = case closedAgree co c of
    AgCon as -> agreeAt as l1 l2
    AgIdx f _ -> case f of {}
    AgRigid r -> case r of {}
closedAgree (CoNth k co) (CNthPro c l1 l2) = case closedAgree co c of
    AgPro as -> agreeAt as l1 l2
    AgIdx (IxPro fs1) (IxPro fs2) -> AgIdx (idxAt fs1 l1) (idxAt fs2 l2)
    AgRigid r -> case r of {}
closedAgree (CoCall f []) (CCall CoArgsNil) = agreeRefl (reflect f)
closedAgree (CoCall f (_ : _)) (CCall (CoArgsCons c cs)) = callAgree @f c cs
closedAgree (CoField _ _ xs co) (CField c _ _ _ fo) = case closedAgree co c of
    AgCon as -> agreeParams fo (agreeAppend xs as)
    AgIdx f _ -> case f of {}
    AgRigid r -> case r of {}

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
closedAgrees :: foreach (kos :: List Co) -> CoArgs sig [] kos ts1 ts2 -> AgreeArgs ts1 ts2
closedAgrees [] CoArgsNil = AgNil
closedAgrees (co : kos) (CoArgsCons c cs) = AgCons (closedAgree co c) (closedAgrees kos cs)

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

-- | Agreeing lists, with the same types appended, agree.
agreeAppend :: foreach (xs :: List Ty) -> AgreeArgs ts1 ts2 -> AgreeArgs (appendTys ts1 xs) (appendTys ts2 xs)
agreeAppend xs AgNil = agreeRefls xs
agreeAppend xs (AgCons a as) = AgCons a (agreeAppend xs as)

-- | A first-order field type at agreeing arguments gives agreeing types.
agreeParams :: FoField f -> AgreeArgs ts1 ts2 -> Agree (substParams ts1 f) (substParams ts2 f)
agreeParams (FoVar (IsNat p)) as = agreeNth p as
agreeParams (FoCon fos) as = AgCon (agreeParamsList fos as)
agreeParams (FoPro fos) as = AgPro (agreeParamsList fos as)

-- | 'agreeParams' on each type of a list.
agreeParamsList :: FoFields us -> AgreeArgs ts1 ts2 -> AgreeArgs (substParamsList ts1 us) (substParamsList ts2 us)
agreeParamsList FoNil _ = AgNil
agreeParamsList (FoCons fo fos) as = AgCons (agreeParams fo as) (agreeParamsList fos as)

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

{- | Consistency for function types: a closed coercion from a function type
relates equal types. See Note [Agreement of closed coercions].
-}
closedFun :: foreach (co :: Co) -> CoHas sig [] co t1 t2 -> Rigid t1 -> t2 :~: t1
closedFun co c rg = case closedAgree co c of
    AgRigid _ -> Refl
    AgCon _ -> case rg of {}
    AgPro _ -> case rg of {}
    AgIdx f _ -> rigidIdx rg f

-- | A function type is not an index form.
rigidIdx :: Rigid t -> IdxForm t -> a
rigidIdx RigArr f = case f of {}
rigidIdx RigAll f = case f of {}
rigidIdx RigPi f = case f of {}
rigidIdx RigCoArr f = case f of {}

{- | Consistency for datatype types: a closed coercion from a datatype type
relates it to the same datatype.
-}
closedCon :: foreach (co :: Co) -> CoHas sig [] co (TCon d ts1) t2 -> JoinCon d ts1 t2
closedCon co c = case closedAgree co c of
    AgCon as -> JoinCon as
    AgIdx f _ -> case f of {}
    AgRigid r -> case r of {}
