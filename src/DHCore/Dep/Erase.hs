{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Coercion erasure for the consistency proof of the second kernel. See
Note [Erased terms].
-}
module DHCore.Dep.Erase (
    eraseTy (..),
    eraseTys (..),
    eraseE (..),
    eraseEs (..),
    bullets (..),
    eraseReflect (..),
    eraseUnreflect (..),
    eraseUnreflects (..),
    eraseApplyArgs (..),
    conArgsUOrd (..),
    eraseShiftE (..),
    eraseSubstTy (..),
    eraseSubstE (..),
    eraseSubstTys (..),
    stepPar (..),
) where

import DHCore.Dep.Context (Got (..), lookupVal)
import DHCore.Dep.Par
import DHCore.Dep.Step
import DHCore.Dep.StepLemmas (AppBeta (..), CaseHit (..), CaseRHit (..), CastPush (..), CoAppBeta (..), TAppBeta (..), shiftCohRepl)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Lookup (..), Sig)
import DHCore.Dep.Untyped
import DHCore.Type (thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Erased terms]
~~~~~~~~~~~~~~~~~~~~~~
The parallel rewrite relation of the thesis works on types without their
coercions (Definition C.47, coercion erasure). Here erasure also removes
the type annotations, so one syntax 'U' holds the erasure of types and of
expressions:

  * a cast is its body, and a coercion is the constant 'bullet' (the
    erasure of 'junkTy');
  * a lambda of any kind is 'ULam', a type application applies the erased
    type, and a coercion application applies 'bullet';
  * a constructor drops its type arguments and keeps its existential types,
    a 'bullet' for each equation, and its fields, in telescope order
    ('conArgsUOrd'); a promoted constructor is the same 'UCon';
  * a @let@ is a beta redex, and a type former is a 'UNode' with a tag
    (0 for a datatype, then function, @forall@, @foreach@ and coercion
    function types), with 'UBind' for a bound body.

Every binder stays, also the binder of a coercion, because the kernel has
one namespace; so erasure commutes with shift and substitution
('eraseShiftE', 'eraseSubstE'), and @erase (reflect e) = erase e@ and
@erase (unreflect t) = erase t@ ('eraseReflect', 'eraseUnreflect').

Unlike Definition C.47, erasure drops the type arguments of a constructor.
In the thesis, the case S_KPush of Lemma C.62 relates the old and the new
type arguments by the induction hypothesis on the coercion of the push, a
premise of the step. The step of the kernel is untyped ('coRight'), so it
has no such premise. Without the type arguments, a push changes nothing in
the erasure. Each step is one parallel step of the erasure ('stepPar').
-}

{- | The erasure of a type. See Note [Erased terms]. The lists are written
with '(:)'. A list literal formerly stopped the equations of the function
from reducing in types at -O1 and above; that bug is fixed in the current
compiler (repros/ListLitCert.hs).
-}
eraseTy :: Ty -> U
eraseTy (TVar x) = UVar x
eraseTy (TArr a b) = UNode (Succ Zero) Zero (eraseTy a : eraseTy b : [])
eraseTy (TAll _ b) = UNode (Succ (Succ Zero)) Zero (UBind (eraseTy b) : [])
eraseTy (TPi a b) = UNode (Succ (Succ (Succ Zero))) Zero (eraseTy a : UBind (eraseTy b) : [])
eraseTy (TCoArr t1 t2 b) = UNode (Succ (Succ (Succ (Succ Zero)))) Zero (eraseTy t1 : eraseTy t2 : UBind (eraseTy b) : [])
eraseTy (TCon d ts) = UNode Zero d (eraseTys ts)
eraseTy (TPro d i ts) = UCon d i (eraseTys ts)
eraseTy (TTm e) = eraseE e

-- | 'eraseTy' on each type of a list.
eraseTys :: List Ty -> List U
eraseTys [] = []
eraseTys (t : ts) = eraseTy t : eraseTys ts

-- | The erasure of an expression. See Note [Erased terms].
eraseE :: Expr -> U
eraseE (EVar x) = UVar x
eraseE (ELam _ b) = ULam (eraseE b)
eraseE (ELamR _ b) = ULam (eraseE b)
eraseE (EApp f a) = UApp (eraseE f) (eraseE a)
eraseE (ETLam _ b) = ULam (eraseE b)
eraseE (ETApp e t) = UApp (eraseE e) (eraseTy t)
eraseE (ECoLam _ _ b) = ULam (eraseE b)
eraseE (ECoApp f _) = UApp (eraseE f) (UNode Zero Zero [])
eraseE (ECast e _) = eraseE e
eraseE (ECon d i _ ord xs kos es) = UCon d i (conArgsUOrd ord xs kos es)
eraseE (ECase e _ alts) = UCase (eraseE e) (eraseEs alts)
eraseE (ECaseR _ e _ _ alts) = UCaseR (eraseE e) (eraseEs alts)
eraseE (ELet _ a b) = UApp (ULam (eraseE b)) (eraseE a)
eraseE (EFix _ e) = UFix (eraseE e)
eraseE (ETy t) = eraseTy t
eraseE (EAbsurd _ _) = UNode (Succ (Succ (Succ (Succ (Succ Zero))))) Zero []

-- | 'eraseE' on each expression of a list.
eraseEs :: List Expr -> List U
eraseEs [] = []
eraseEs (e : es) = eraseE e : eraseEs es

-- | A 'bullet' for each coercion of a list.
bullets :: List Co -> List U
bullets [] = []
bullets (_ : kos) = UNode Zero Zero [] : bullets kos

-- | The erasure of the type form of an expression is its erasure.
eraseReflect :: foreach (e :: Expr) -> eraseTy (reflect e) :~: eraseE e
eraseReflect (EVar _) = Refl
eraseReflect (ECon d i ts ord xs kos es) = eraseReflectCon d i ts ord xs kos es
eraseReflect (ELam _ _) = Refl
eraseReflect (ELamR _ _) = Refl
eraseReflect (EApp _ _) = Refl
eraseReflect (ETLam _ _) = Refl
eraseReflect (ETApp _ _) = Refl
eraseReflect (ECoLam _ _ _) = Refl
eraseReflect (ECoApp _ _) = Refl
eraseReflect (ECast _ _) = Refl
eraseReflect (ECase _ _ _) = Refl
eraseReflect (ECaseR _ _ _ _ _) = Refl
eraseReflect (ELet _ _ _) = Refl
eraseReflect (EFix _ _) = Refl
eraseReflect (ETy _) = Refl
eraseReflect (EAbsurd _ _) = Refl

-- | 'eraseReflect' for a constructor.
eraseReflectCon ::
    foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    eraseTy (reflectCon d i ts ord xs kos es) :~: eraseE (ECon d i ts ord xs kos es)
eraseReflectCon _ _ [] ord [] [] es = case eraseReflectFieldsU ord es of
    Refl -> Refl
eraseReflectCon _ _ (_ : _) _ _ _ _ = Refl
eraseReflectCon _ _ [] _ (_ : _) _ _ = Refl
eraseReflectCon _ _ [] _ [] (_ : _) _ = Refl

-- | The erasures of the arguments of a constructor, in telescope order.
conArgsUOrd :: List SlotTag -> List Ty -> List Co -> List Expr -> List U
conArgsUOrd [] _ _ _ = []
conArgsUOrd (TagTy : ord) (x : xs) kos es = eraseTy x : conArgsUOrd ord xs kos es
conArgsUOrd (TagTy : _) [] _ _ = []
conArgsUOrd (TagCo : ord) xs (_ : kos) es = UNode Zero Zero [] : conArgsUOrd ord xs kos es
conArgsUOrd (TagCo : _) _ [] _ = []
conArgsUOrd (TagTm : ord) xs kos (e : es) = eraseE e : conArgsUOrd ord xs kos es
conArgsUOrd (TagTm : _) _ _ [] = []

-- | The erasures of the forms at the field tags of a telescope.
eraseReflectFieldsU ::
    foreach (ord :: List SlotTag) (es :: List Expr) ->
    eraseTys (reflectFields ord es) :~: conArgsUOrd ord [] [] es
eraseReflectFieldsU [] [] = Refl
eraseReflectFieldsU [] (_ : _) = Refl
eraseReflectFieldsU (TagTy : _) _ = Refl
eraseReflectFieldsU (TagCo : _) _ = Refl
eraseReflectFieldsU (TagTm : _) [] = Refl
eraseReflectFieldsU (TagTm : ord) (e : es) = case eraseReflect e of
    Refl -> case eraseReflectFieldsU ord es of
        Refl -> Refl

-- | 'eraseReflect' on each expression of a list.
eraseReflects :: foreach (es :: List Expr) -> eraseTys (reflects es) :~: eraseEs es
eraseReflects [] = Refl
eraseReflects (e : es) = case eraseReflect e of
    Refl -> case eraseReflects es of
        Refl -> Refl

-- | The erasure of the canonical expression of a type is its erasure.
eraseUnreflect :: foreach (t :: Ty) -> eraseE (unreflect t) :~: eraseTy t
eraseUnreflect (TVar _) = Refl
eraseUnreflect (TPro _ _ ts) = case conArgsUOrdTagsTmTys ts of
    Refl -> Refl
eraseUnreflect (TTm _) = Refl
eraseUnreflect (TArr _ _) = Refl
eraseUnreflect (TAll _ _) = Refl
eraseUnreflect (TPi _ _) = Refl
eraseUnreflect (TCoArr _ _ _) = Refl
eraseUnreflect (TCon _ _) = Refl

-- | 'eraseUnreflect' on each type of a list.
eraseUnreflects :: foreach (ts :: List Ty) -> eraseEs (unreflects ts) :~: eraseTys ts
eraseUnreflects [] = Refl
eraseUnreflects (t : ts) = case eraseUnreflect t of
    Refl -> case eraseUnreflects ts of
        Refl -> Refl

-- | The arguments at the field tags of the canonical expressions of types.
conArgsUOrdTagsTmTys ::
    foreach (ts :: List Ty) ->
    conArgsUOrd (tagsTmTys ts) [] [] (unreflects ts) :~: eraseTys ts
conArgsUOrdTagsTmTys [] = Refl
conArgsUOrdTagsTmTys (t : ts) = case eraseUnreflect t of
    Refl -> case conArgsUOrdTagsTmTys ts of
        Refl -> Refl

-- | Erasure commutes with a shift.
eraseShiftTy :: foreach (c :: Nat) (t :: Ty) -> eraseTy (shiftTy c t) :~: shiftU c (eraseTy t)
eraseShiftTy _ (TVar _) = Refl
eraseShiftTy c (TArr a b) = case eraseShiftTy c a of
    Refl -> case eraseShiftTy c b of
        Refl -> Refl
eraseShiftTy c (TAll _ b) = case eraseShiftTy (Succ c) b of
    Refl -> Refl
eraseShiftTy c (TPi a b) = case eraseShiftTy c a of
    Refl -> case eraseShiftTy (Succ c) b of
        Refl -> Refl
eraseShiftTy c (TCoArr t1 t2 b) = case eraseShiftTy c t1 of
    Refl -> case eraseShiftTy c t2 of
        Refl -> case eraseShiftTy (Succ c) b of
            Refl -> Refl
eraseShiftTy c (TCon _ ts) = case eraseShiftTys c ts of
    Refl -> Refl
eraseShiftTy c (TPro _ _ ts) = case eraseShiftTys c ts of
    Refl -> Refl
eraseShiftTy c (TTm e) = eraseShiftE c e

-- | 'eraseShiftTy' on each type of a list.
eraseShiftTys :: foreach (c :: Nat) (ts :: List Ty) -> eraseTys (shiftTys c ts) :~: shiftUs c (eraseTys ts)
eraseShiftTys _ [] = Refl
eraseShiftTys c (t : ts) = case eraseShiftTy c t of
    Refl -> case eraseShiftTys c ts of
        Refl -> Refl

-- | 'eraseShiftTy' for an expression.
eraseShiftE :: foreach (c :: Nat) (e :: Expr) -> eraseE (shiftE c e) :~: shiftU c (eraseE e)
eraseShiftE _ (EVar _) = Refl
eraseShiftE c (ELam _ b) = case eraseShiftE (Succ c) b of
    Refl -> Refl
eraseShiftE c (ELamR _ b) = case eraseShiftE (Succ c) b of
    Refl -> Refl
eraseShiftE c (EApp f a) = case eraseShiftE c f of
    Refl -> case eraseShiftE c a of
        Refl -> Refl
eraseShiftE c (ETLam _ b) = case eraseShiftE (Succ c) b of
    Refl -> Refl
eraseShiftE c (ETApp e t) = case eraseShiftE c e of
    Refl -> case eraseShiftTy c t of
        Refl -> Refl
eraseShiftE c (ECoLam _ _ b) = case eraseShiftE (Succ c) b of
    Refl -> Refl
eraseShiftE c (ECoApp f _) = case eraseShiftE c f of
    Refl -> Refl
eraseShiftE c (ECast e _) = eraseShiftE c e
eraseShiftE c (ECon _ _ _ ord xs kos es) = case shiftConArgsUOrd c ord xs kos es of
    Refl -> Refl
eraseShiftE c (ECase e _ alts) = case eraseShiftE c e of
    Refl -> case eraseShiftEs c alts of
        Refl -> Refl
eraseShiftE c (ECaseR _ e _ _ alts) = case eraseShiftE c e of
    Refl -> case eraseShiftEs c alts of
        Refl -> Refl
eraseShiftE c (ELet _ a b) = case eraseShiftE c a of
    Refl -> case eraseShiftE (Succ c) b of
        Refl -> Refl
eraseShiftE c (EFix _ e) = case eraseShiftE (Succ c) e of
    Refl -> Refl
eraseShiftE c (ETy t) = eraseShiftTy c t
eraseShiftE _ (EAbsurd _ _) = Refl

-- | A shift moves into the erasures of the arguments of a constructor.
shiftConArgsUOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    conArgsUOrd ord (shiftTys c xs) (shiftCos c kos) (shiftEs c es) :~: shiftUs c (conArgsUOrd ord xs kos es)
shiftConArgsUOrd _ [] _ _ _ = Refl
shiftConArgsUOrd c (TagTy : ord) (x : xs) kos es = case eraseShiftTy c x of
    Refl -> case shiftConArgsUOrd c ord xs kos es of
        Refl -> Refl
shiftConArgsUOrd _ (TagTy : _) [] _ _ = Refl
shiftConArgsUOrd c (TagCo : ord) xs (_ : kos) es = case shiftConArgsUOrd c ord xs kos es of
    Refl -> Refl
shiftConArgsUOrd _ (TagCo : _) _ [] _ = Refl
shiftConArgsUOrd c (TagTm : ord) xs kos (e : es) = case eraseShiftE c e of
    Refl -> case shiftConArgsUOrd c ord xs kos es of
        Refl -> Refl
shiftConArgsUOrd _ (TagTm : _) _ _ [] = Refl

-- | 'eraseShiftE' on each expression of a list.
eraseShiftEs :: foreach (c :: Nat) (es :: List Expr) -> eraseEs (shiftEs c es) :~: shiftUs c (eraseEs es)
eraseShiftEs _ [] = Refl
eraseShiftEs c (e : es) = case eraseShiftE c e of
    Refl -> case eraseShiftEs c es of
        Refl -> Refl

-- | A shift keeps the number of coercions.
bulletsShift :: foreach (c :: Nat) (kos :: List Co) -> bullets (shiftCos c kos) :~: bullets kos
bulletsShift _ [] = Refl
bulletsShift c (_ : kos) = case bulletsShift c kos of
    Refl -> Refl

-- | A shift keeps the bullets.
shiftBullets :: foreach (c :: Nat) (kos :: List Co) -> shiftUs c (bullets kos) :~: bullets kos
shiftBullets _ [] = Refl
shiftBullets c (_ : kos) = case shiftBullets c kos of
    Refl -> Refl

-- | A substitution keeps the number of coercions.
bulletsSubst :: foreach (c :: Nat) (s :: Repl) (kos :: List Co) -> bullets (substCos c s kos) :~: bullets kos
bulletsSubst _ _ [] = Refl
bulletsSubst c s (_ : kos) = case bulletsSubst c s kos of
    Refl -> Refl

-- | A substitution keeps the bullets.
substBullets :: foreach (c :: Nat) (u :: U) (kos :: List Co) -> substUs c u (bullets kos) :~: bullets kos
substBullets _ _ [] = Refl
substBullets c u (_ : kos) = case substBullets c u kos of
    Refl -> Refl

-- | Erasure commutes with a coherent substitution.
eraseSubstTy ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (t :: Ty) ->
    eraseTy (substTy c (cohRepl k0 e0) t) :~: substU c (eraseE e0) (eraseTy t)
eraseSubstTy c k0 e0 (TVar x) = eraseVarTy k0 e0 (thick c x)
eraseSubstTy c k0 e0 (TArr a b) = case eraseSubstTy c k0 e0 a of
    Refl -> case eraseSubstTy c k0 e0 b of
        Refl -> Refl
eraseSubstTy c k0 e0 (TAll _ b) = case shiftCohRepl Zero k0 e0 of
    Refl -> case eraseSubstTy (Succ c) (shiftCo Zero k0) (shiftE Zero e0) b of
        Refl -> case eraseShiftE Zero e0 of
            Refl -> Refl
eraseSubstTy c k0 e0 (TPi a b) = case shiftCohRepl Zero k0 e0 of
    Refl -> case eraseSubstTy c k0 e0 a of
        Refl -> case eraseSubstTy (Succ c) (shiftCo Zero k0) (shiftE Zero e0) b of
            Refl -> case eraseShiftE Zero e0 of
                Refl -> Refl
eraseSubstTy c k0 e0 (TCoArr t1 t2 b) = case shiftCohRepl Zero k0 e0 of
    Refl -> case eraseSubstTy c k0 e0 t1 of
        Refl -> case eraseSubstTy c k0 e0 t2 of
            Refl -> case eraseSubstTy (Succ c) (shiftCo Zero k0) (shiftE Zero e0) b of
                Refl -> case eraseShiftE Zero e0 of
                    Refl -> Refl
eraseSubstTy c k0 e0 (TCon _ ts) = case eraseSubstTys c k0 e0 ts of
    Refl -> Refl
eraseSubstTy c k0 e0 (TPro _ _ ts) = case eraseSubstTys c k0 e0 ts of
    Refl -> Refl
eraseSubstTy c k0 e0 (TTm e) = eraseSubstE c k0 e0 e

-- | The variable case of 'eraseSubstTy'.
eraseVarTy ::
    foreach (k0 :: Co) (e0 :: Expr) (m :: Maybe Nat) ->
    eraseTy (substVar (cohRepl k0 e0) m) :~: substVarU (eraseE e0) m
eraseVarTy _ e0 Nothing = eraseReflect e0
eraseVarTy _ _ (Just _) = Refl

-- | 'eraseSubstTy' on each type of a list.
eraseSubstTys ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (ts :: List Ty) ->
    eraseTys (substTys c (cohRepl k0 e0) ts) :~: substUs c (eraseE e0) (eraseTys ts)
eraseSubstTys _ _ _ [] = Refl
eraseSubstTys c k0 e0 (t : ts) = case eraseSubstTy c k0 e0 t of
    Refl -> case eraseSubstTys c k0 e0 ts of
        Refl -> Refl

-- | 'eraseSubstTy' for an expression.
eraseSubstE ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (e :: Expr) ->
    eraseE (substE c (cohRepl k0 e0) e) :~: substU c (eraseE e0) (eraseE e)
eraseSubstE c k0 e0 (EVar x) = eraseVarE k0 e0 (thick c x)
eraseSubstE c k0 e0 (ELam _ b) = case underE c k0 e0 b of
    Refl -> Refl
eraseSubstE c k0 e0 (ELamR _ b) = case underE c k0 e0 b of
    Refl -> Refl
eraseSubstE c k0 e0 (EApp f a) = case eraseSubstE c k0 e0 f of
    Refl -> case eraseSubstE c k0 e0 a of
        Refl -> Refl
eraseSubstE c k0 e0 (ETLam _ b) = case underE c k0 e0 b of
    Refl -> Refl
eraseSubstE c k0 e0 (ETApp e t) = case eraseSubstE c k0 e0 e of
    Refl -> case eraseSubstTy c k0 e0 t of
        Refl -> Refl
eraseSubstE c k0 e0 (ECoLam _ _ b) = case underE c k0 e0 b of
    Refl -> Refl
eraseSubstE c k0 e0 (ECoApp f _) = case eraseSubstE c k0 e0 f of
    Refl -> Refl
eraseSubstE c k0 e0 (ECast e _) = eraseSubstE c k0 e0 e
eraseSubstE c k0 e0 (ECon _ _ _ ord xs kos es) = case substConArgsUOrd c k0 e0 ord xs kos es of
    Refl -> Refl
eraseSubstE c k0 e0 (ECase e _ alts) = case eraseSubstE c k0 e0 e of
    Refl -> case eraseSubstEs c k0 e0 alts of
        Refl -> Refl
eraseSubstE c k0 e0 (ECaseR _ e _ _ alts) = case eraseSubstE c k0 e0 e of
    Refl -> case eraseSubstEs c k0 e0 alts of
        Refl -> Refl
eraseSubstE c k0 e0 (ELet _ a b) = case eraseSubstE c k0 e0 a of
    Refl -> case underE c k0 e0 b of
        Refl -> Refl
eraseSubstE c k0 e0 (EFix _ e) = case underE c k0 e0 e of
    Refl -> Refl
eraseSubstE c k0 e0 (ETy t) = eraseSubstTy c k0 e0 t
eraseSubstE _ _ _ (EAbsurd _ _) = Refl

-- | 'eraseSubstE' under one binder.
underE ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (b :: Expr) ->
    eraseE (substE (Succ c) (shiftRepl Zero (cohRepl k0 e0)) b) :~: substU (Succ c) (shiftU Zero (eraseE e0)) (eraseE b)
underE c k0 e0 b = case shiftCohRepl Zero k0 e0 of
    Refl -> case eraseSubstE (Succ c) (shiftCo Zero k0) (shiftE Zero e0) b of
        Refl -> case eraseShiftE Zero e0 of
            Refl -> Refl

-- | The variable case of 'eraseSubstE'.
eraseVarE ::
    foreach (k0 :: Co) (e0 :: Expr) (m :: Maybe Nat) ->
    eraseE (substEVar (cohRepl k0 e0) m) :~: substVarU (eraseE e0) m
eraseVarE _ _ Nothing = Refl
eraseVarE _ _ (Just _) = Refl

-- | 'eraseSubstE' on each expression of a list.
eraseSubstEs ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (es :: List Expr) ->
    eraseEs (substEs c (cohRepl k0 e0) es) :~: substUs c (eraseE e0) (eraseEs es)
eraseSubstEs _ _ _ [] = Refl
eraseSubstEs c k0 e0 (e : es) = case eraseSubstE c k0 e0 e of
    Refl -> case eraseSubstEs c k0 e0 es of
        Refl -> Refl

-- | A substitution moves into the erasures of the arguments of a constructor.
substConArgsUOrd ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    conArgsUOrd ord (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es)
        :~: substUs c (eraseE e0) (conArgsUOrd ord xs kos es)
substConArgsUOrd _ _ _ [] _ _ _ = Refl
substConArgsUOrd c k0 e0 (TagTy : ord) (x : xs) kos es = case eraseSubstTy c k0 e0 x of
    Refl -> case substConArgsUOrd c k0 e0 ord xs kos es of
        Refl -> Refl
substConArgsUOrd _ _ _ (TagTy : _) [] _ _ = Refl
substConArgsUOrd c k0 e0 (TagCo : ord) xs (_ : kos) es = case substConArgsUOrd c k0 e0 ord xs kos es of
    Refl -> Refl
substConArgsUOrd _ _ _ (TagCo : _) _ [] _ = Refl
substConArgsUOrd c k0 e0 (TagTm : ord) xs kos (e : es) = case eraseSubstE c k0 e0 e of
    Refl -> case substConArgsUOrd c k0 e0 ord xs kos es of
        Refl -> Refl
substConArgsUOrd _ _ _ (TagTm : _) _ _ [] = Refl

-- | The erasure of an application to types.
eraseApplyTys :: foreach (f :: Expr) (xs :: List Ty) -> eraseE (applyTys f xs) :~: applyU (eraseE f) (eraseTys xs)
eraseApplyTys _ [] = Refl
eraseApplyTys f (x : xs) = eraseApplyTys (ETApp f x) xs

-- | The erasure of an application to coercions.
eraseApplyCos :: foreach (f :: Expr) (kos :: List Co) -> eraseE (applyCos f kos) :~: applyU (eraseE f) (bullets kos)
eraseApplyCos _ [] = Refl
eraseApplyCos f (k : kos) = eraseApplyCos (ECoApp f k) kos

-- | The erasure of an application to expressions.
eraseApplyArgs :: foreach (f :: Expr) (es :: List Expr) -> eraseE (applyArgs f es) :~: applyU (eraseE f) (eraseEs es)
eraseApplyArgs _ [] = Refl
eraseApplyArgs f (e : es) = eraseApplyArgs (EApp f e) es

-- | The erasure of an alternative at its position.
eraseLookup :: foreach (alts :: List Expr) -> Lookup alts i alt -> nthU (eraseEs alts) i :~: eraseE alt
eraseLookup (_ : _) Here = Refl
eraseLookup (_ : alts) (There l) = eraseLookup alts l
eraseLookup [] l = case l of {}

-- | The pushed coercions at no coercions are no coercions.
pushKosOrdNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    pushKosOrd ord j co xs k [] es kos0 es0 :~: []
pushKosOrdNil [] _ _ _ _ _ _ _ = Refl
pushKosOrdNil (TagTy : ord) j co xs k es kos0 es0 = pushKosOrdNil ord j co xs k es kos0 es0
pushKosOrdNil (TagCo : ord) j co xs k es kos0 es0 = pushKosOrdNil ord j co xs (Succ (Succ k)) es kos0 es0
pushKosOrdNil (TagTm : ord) j co xs k (_ : es) kos0 es0 = pushKosOrdNil ord j co xs (Succ k) es kos0 es0
pushKosOrdNil (TagTm : ord) j co xs k [] kos0 es0 = pushKosOrdNil ord j co xs (Succ k) [] kos0 es0

-- | The pushed fields at no fields are no fields.
pushEsOrdNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (kos0 :: List Co) (es0 :: List Expr) ->
    pushEsOrd ord j co xs k kos [] kos0 es0 :~: []
pushEsOrdNil [] _ _ _ _ _ _ _ = Refl
pushEsOrdNil (TagTy : ord) j co xs k kos kos0 es0 = pushEsOrdNil ord j co xs k kos kos0 es0
pushEsOrdNil (TagCo : ord) j co xs k (_ : kos) kos0 es0 = pushEsOrdNil ord j co xs (Succ (Succ k)) kos kos0 es0
pushEsOrdNil (TagCo : ord) j co xs k [] kos0 es0 = pushEsOrdNil ord j co xs (Succ (Succ k)) [] kos0 es0
pushEsOrdNil (TagTm : ord) j co xs k kos kos0 es0 = pushEsOrdNil ord j co xs (Succ k) kos kos0 es0

-- | The pushed arguments of a constructor are parallel steps of its arguments.
parsConArgsUOrdPush ::
    foreach (ord :: List SlotTag) (j :: Nat) (co :: Co) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) ->
    Pars (conArgsUOrd ord xs kos es) (conArgsUOrd ord xs (pushKosOrd ord j co xsAll k kos es kosAll esAll) (pushEsOrd ord j co xsAll k kos es kosAll esAll))
parsConArgsUOrdPush [] _ _ _ _ _ _ _ _ _ = PNil
parsConArgsUOrdPush (TagTy : ord) j co xsAll kosAll esAll (x : xs) k kos es = PCons (parRefl (eraseTy x)) (parsConArgsUOrdPush ord j co xsAll kosAll esAll xs k kos es)
parsConArgsUOrdPush (TagTy : _) _ _ _ _ _ [] _ _ _ = PNil
parsConArgsUOrdPush (TagCo : ord) j co xsAll kosAll esAll xs k (_ : kos) es = PCons (parRefl (UNode Zero Zero [])) (parsConArgsUOrdPush ord j co xsAll kosAll esAll xs (Succ (Succ k)) kos es)
parsConArgsUOrdPush (TagCo : ord) j co xsAll kosAll esAll xs k [] es = case pushKosOrdNil ord j co xsAll (Succ (Succ k)) es kosAll esAll of
    Refl -> PNil
parsConArgsUOrdPush (TagTm : ord) j co xsAll kosAll esAll xs k kos (e : es) = PCons (parRefl (eraseE e)) (parsConArgsUOrdPush ord j co xsAll kosAll esAll xs (Succ k) kos es)
parsConArgsUOrdPush (TagTm : ord) j co xsAll kosAll esAll xs k kos [] = case pushEsOrdNil ord j co xsAll (Succ k) kos kosAll esAll of
    Refl -> PNil

-- | The erasure of the tagged application of an alternative.
eraseApplyOrd ::
    foreach (ord :: List SlotTag) (f :: Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    eraseE (applyOrd ord f xs kos es) :~: applyU (eraseE f) (conArgsUOrd ord xs kos es)
eraseApplyOrd [] _ _ _ _ = Refl
eraseApplyOrd (TagTy : ord) f (x : xs) kos es = eraseApplyOrd ord (ETApp f x) xs kos es
eraseApplyOrd (TagTy : _) _ [] _ _ = Refl
eraseApplyOrd (TagCo : ord) f xs (k : kos) es = eraseApplyOrd ord (ECoApp f k) xs kos es
eraseApplyOrd (TagCo : _) _ _ [] _ = Refl
eraseApplyOrd (TagTm : ord) f xs kos (e : es) = eraseApplyOrd ord (EApp f e) xs kos es
eraseApplyOrd (TagTm : _) _ _ _ [] = Refl

{- | A step is one parallel step of the erasure. See Note [Erased terms] and
Note [Retained subterms in the step lemmas] in "DHCore.Dep.StepLemmas".
-}
stepPar :: forall e'. foreach (sig :: Sig) (e :: Expr) -> Step sig e e' -> Par (eraseE e) (eraseE e')
stepPar sig (EApp f a) st = case st of
    SAppL st' -> PApp (stepPar sig f st') (parRefl (eraseE a))
    SBeta -> betaPar f a ABeta
    SBetaR -> betaPar f a ABetaR
stepPar sig (ETApp e t) st = case st of
    STAppL st' -> PApp (stepPar sig e st') (parRefl (eraseTy t))
    STBeta -> tbetaPar e t ATBeta
stepPar sig (ECoApp f co) st = case st of
    SCoAppL st' -> PApp (stepPar sig f st') (PNode PNil)
    SCoBeta -> cobetaPar f co ACoBeta
stepPar sig (ECast e co) st = case st of
    SCastCong st' -> stepPar sig e st'
    SCastLam _ -> parRefl (eraseE e)
    SPush eq -> pushPar sig e co (APush eq)
stepPar sig (ECase e r alts) st = case st of
    SCaseScrut st' -> PCase (stepPar sig e st') (parRefls (eraseEs alts))
    SCase l -> casePar e alts (ACase l)
stepPar sig (ECaseR _ e co _ alts) st = case st of
    SCaseRScrut st' -> PCaseR (stepPar sig e st') (parRefls (eraseEs alts))
    SCaseR l -> caseRPar e co alts (ACaseR l)
stepPar _ (ELet _ a b) SLet = case eraseSubstE Zero (CoRefl (TCon Zero [])) a b of
    Refl -> PBeta (parRefl (eraseE b)) (parRefl (eraseE a))
stepPar _ (EFix t e) SFix = case eraseSubstE Zero (CoRefl (TCon Zero [])) (EFix t e) e of
    Refl -> PUnroll (parRefl (eraseE e))
stepPar _ (EVar _) st = case st of {}
stepPar _ (ELam _ _) st = case st of {}
stepPar _ (ELamR _ _) st = case st of {}
stepPar _ (ETLam _ _) st = case st of {}
stepPar _ (ECoLam _ _ _) st = case st of {}
stepPar _ (ECon _ _ _ _ _ _ _) st = case st of {}
stepPar _ (ETy _) st = case st of {}
stepPar _ (EAbsurd _ _) st = case st of {}

-- | The beta steps of 'stepPar'.
betaPar :: forall e'. foreach (f :: Expr) (a :: Expr) -> AppBeta f a e' -> Par (eraseE (EApp f a)) (eraseE e')
betaPar (ELam _ b) a ABeta = case eraseSubstE Zero (CoRefl (TCon Zero [])) a b of
    Refl -> PBeta (parRefl (eraseE b)) (parRefl (eraseE a))
betaPar (ELamR _ b) a ABetaR = case eraseSubstE Zero (CoRefl (TCon Zero [])) a b of
    Refl -> PBeta (parRefl (eraseE b)) (parRefl (eraseE a))
betaPar (EVar _) _ ev = case ev of {}
betaPar (EApp _ _) _ ev = case ev of {}
betaPar (ETLam _ _) _ ev = case ev of {}
betaPar (ETApp _ _) _ ev = case ev of {}
betaPar (ECoLam _ _ _) _ ev = case ev of {}
betaPar (ECoApp _ _) _ ev = case ev of {}
betaPar (ECast _ _) _ ev = case ev of {}
betaPar (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
betaPar (ECase _ _ _) _ ev = case ev of {}
betaPar (ECaseR _ _ _ _ _) _ ev = case ev of {}
betaPar (ELet _ _ _) _ ev = case ev of {}
betaPar (EFix _ _) _ ev = case ev of {}
betaPar (ETy _) _ ev = case ev of {}
betaPar (EAbsurd _ _) _ ev = case ev of {}

-- | The beta step of 'stepPar' for a type application.
tbetaPar :: forall e'. foreach (f :: Expr) (t :: Ty) -> TAppBeta f t e' -> Par (eraseE (ETApp f t)) (eraseE e')
tbetaPar (ETLam _ b) t ATBeta = case eraseSubstE Zero (CoRefl (TCon Zero [])) (unreflect t) b of
    Refl -> case eraseUnreflect t of
        Refl -> PBeta (parRefl (eraseE b)) (parRefl (eraseTy t))
tbetaPar (EVar _) _ ev = case ev of {}
tbetaPar (ELam _ _) _ ev = case ev of {}
tbetaPar (ELamR _ _) _ ev = case ev of {}
tbetaPar (EApp _ _) _ ev = case ev of {}
tbetaPar (ETApp _ _) _ ev = case ev of {}
tbetaPar (ECoLam _ _ _) _ ev = case ev of {}
tbetaPar (ECoApp _ _) _ ev = case ev of {}
tbetaPar (ECast _ _) _ ev = case ev of {}
tbetaPar (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
tbetaPar (ECase _ _ _) _ ev = case ev of {}
tbetaPar (ECaseR _ _ _ _ _) _ ev = case ev of {}
tbetaPar (ELet _ _ _) _ ev = case ev of {}
tbetaPar (EFix _ _) _ ev = case ev of {}
tbetaPar (ETy _) _ ev = case ev of {}
tbetaPar (EAbsurd _ _) _ ev = case ev of {}

-- | The beta step of 'stepPar' for a coercion application.
cobetaPar :: forall e'. foreach (f :: Expr) (co :: Co) -> CoAppBeta f co e' -> Par (eraseE (ECoApp f co)) (eraseE e')
cobetaPar (ECoLam _ _ b) co ACoBeta = case eraseSubstE Zero co (ETy (TCon Zero [])) b of
    Refl -> PBeta (parRefl (eraseE b)) (PNode PNil)
cobetaPar (EVar _) _ ev = case ev of {}
cobetaPar (ELam _ _) _ ev = case ev of {}
cobetaPar (ELamR _ _) _ ev = case ev of {}
cobetaPar (EApp _ _) _ ev = case ev of {}
cobetaPar (ETLam _ _) _ ev = case ev of {}
cobetaPar (ETApp _ _) _ ev = case ev of {}
cobetaPar (ECoApp _ _) _ ev = case ev of {}
cobetaPar (ECast _ _) _ ev = case ev of {}
cobetaPar (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
cobetaPar (ECase _ _ _) _ ev = case ev of {}
cobetaPar (ECaseR _ _ _ _ _) _ ev = case ev of {}
cobetaPar (ELet _ _ _) _ ev = case ev of {}
cobetaPar (EFix _ _) _ ev = case ev of {}
cobetaPar (ETy _) _ ev = case ev of {}
cobetaPar (EAbsurd _ _) _ ev = case ev of {}

-- | The push step of 'stepPar': the erasure does not change.
pushPar :: forall e'. foreach (sig :: Sig) (e :: Expr) (co :: Co) -> CastPush sig e co e' -> Par (eraseE (ECast e co)) (eraseE e')
pushPar _ (ECon d j _ ord xs kos es) co (APush _) = PCon (parsConArgsUOrdPush ord j co xs kos es xs Zero kos es)
pushPar _ (EVar _) _ ev = case ev of {}
pushPar _ (ELam _ _) _ ev = case ev of {}
pushPar _ (ELamR _ _) _ ev = case ev of {}
pushPar _ (EApp _ _) _ ev = case ev of {}
pushPar _ (ETLam _ _) _ ev = case ev of {}
pushPar _ (ETApp _ _) _ ev = case ev of {}
pushPar _ (ECoLam _ _ _) _ ev = case ev of {}
pushPar _ (ECoApp _ _) _ ev = case ev of {}
pushPar _ (ECast _ _) _ ev = case ev of {}
pushPar _ (ECase _ _ _) _ ev = case ev of {}
pushPar _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
pushPar _ (ELet _ _ _) _ ev = case ev of {}
pushPar _ (EFix _ _) _ ev = case ev of {}
pushPar _ (ETy _) _ ev = case ev of {}
pushPar _ (EAbsurd _ _) _ ev = case ev of {}

-- | The match step of 'stepPar' for an ordinary match.
casePar :: forall e'. foreach (e :: Expr) (alts :: List Expr) -> CaseHit e alts e' -> Par (UCase (eraseE e) (eraseEs alts)) (eraseE e')
casePar (ECon _ _ _ ord xs kos es) alts (ACase l) = case lookupVal alts l of
    Got alt Refl -> case eraseApplyOrd ord alt xs kos es of
        Refl -> case eraseLookup alts l of
            Refl -> PMatch (parRefls (conArgsUOrd ord xs kos es)) (parRefls (eraseEs alts))
casePar (EVar _) _ ev = case ev of {}
casePar (ELam _ _) _ ev = case ev of {}
casePar (ELamR _ _) _ ev = case ev of {}
casePar (EApp _ _) _ ev = case ev of {}
casePar (ETLam _ _) _ ev = case ev of {}
casePar (ETApp _ _) _ ev = case ev of {}
casePar (ECoLam _ _ _) _ ev = case ev of {}
casePar (ECoApp _ _) _ ev = case ev of {}
casePar (ECast _ _) _ ev = case ev of {}
casePar (ECase _ _ _) _ ev = case ev of {}
casePar (ECaseR _ _ _ _ _) _ ev = case ev of {}
casePar (ELet _ _ _) _ ev = case ev of {}
casePar (EFix _ _) _ ev = case ev of {}
casePar (ETy _) _ ev = case ev of {}
casePar (EAbsurd _ _) _ ev = case ev of {}

-- | The match step of 'stepPar' for a retained match.
caseRPar ::
    forall e'.
    foreach (e :: Expr) (co :: Co) (alts :: List Expr) ->
    CaseRHit e co alts e' ->
    Par (UCaseR (eraseE e) (eraseEs alts)) (eraseE e')
caseRPar (ECon _ _ [] ord [] [] es) _ alts (ACaseR l) = case lookupVal alts l of
    Got alt Refl -> case eraseApplyOrd ord alt [] [] es of
        Refl -> case eraseLookup alts l of
            Refl -> PMatchR (parRefls (conArgsUOrd ord [] [] es)) (parRefls (eraseEs alts))
caseRPar (ECon _ _ (_ : _) _ _ _ _) _ _ ev = case ev of {}
caseRPar (ECon _ _ [] _ (_ : _) _ _) _ _ ev = case ev of {}
caseRPar (ECon _ _ [] _ [] (_ : _) _) _ _ ev = case ev of {}
caseRPar (EVar _) _ _ ev = case ev of {}
caseRPar (ELam _ _) _ _ ev = case ev of {}
caseRPar (ELamR _ _) _ _ ev = case ev of {}
caseRPar (EApp _ _) _ _ ev = case ev of {}
caseRPar (ETLam _ _) _ _ ev = case ev of {}
caseRPar (ETApp _ _) _ _ ev = case ev of {}
caseRPar (ECoLam _ _ _) _ _ ev = case ev of {}
caseRPar (ECoApp _ _) _ _ ev = case ev of {}
caseRPar (ECast _ _) _ _ ev = case ev of {}
caseRPar (ECase _ _ _) _ _ ev = case ev of {}
caseRPar (ECaseR _ _ _ _ _) _ _ ev = case ev of {}
caseRPar (ELet _ _ _) _ _ ev = case ev of {}
caseRPar (EFix _ _) _ _ ev = case ev of {}
caseRPar (ETy _) _ _ ev = case ev of {}
caseRPar (EAbsurd _ _) _ _ ev = case ev of {}
