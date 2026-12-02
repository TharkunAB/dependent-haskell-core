{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Coercion erasure for the consistency proof of the second kernel. See Note
[Erased terms].
-}
module DHCore.Dep.Erase (
    eraseKind (..),
    eraseTy (..),
    eraseTys (..),
    eraseE (..),
    eraseEs (..),
    eraseSubstParamsKind (..),
    eraseSubstParams (..),
    eraseReflect (..),
    eraseUnreflect (..),
    eraseUnreflects (..),
    eraseApplyArgs (..),
    eraseApplyOrd (..),
    eraseLookup (..),
    lookupErase (..),
    callErase (..),
    conArgsUOrd (..),
    eraseShiftKind (..),
    eraseShiftTy (..),
    eraseShiftTys (..),
    eraseShiftE (..),
    eraseSubstKind (..),
    eraseSubstTy (..),
    eraseSubstE (..),
    eraseSubstTys (..),
    eraseInstTy (..),
    eraseInstTm (..),
    eraseInstCo (..),
    pushKosOrdNil (..),
    pushEsOrdNil (..),
    pushKosOrdRNil (..),
    pushEsOrdRNil (..),
    eraseEnvTysPush (..),
    eraseEnvTysPushR (..),
    appendUs (..),
    eraseAppendTys (..),
) where

import DHCore.Dep.Ends (pushEsOrd (..), pushEsOrdR (..))
import DHCore.Dep.Sig (Lookup (..), NoTmKind (..), NoTmTy (..), NoTmTys (..), Slot (..), envTys (..), slotOrder (..))
import DHCore.Dep.Step
import DHCore.Dep.StepLemmas (shiftCohRepl)
import DHCore.Dep.Syntax
import DHCore.Dep.Untyped
import DHCore.Type (thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Erased terms]
~~~~~~~~~~~~~~~~~~~~~~
The parallel rewrite relation of the thesis works on types without their
coercions (Definition C.47, coercion erasure). Here erasure also removes
type annotations, so one syntax 'U' holds the erasure of types and of
expressions:

  * a cast is its body, and a coercion is the constant 'bullet' (the
    erasure of 'junkTy');
  * a lambda of any kind is 'ULam', a type application applies the erased
    type, and a coercion application applies 'bullet';
  * a constructor drops its type arguments and keeps its existential types,
    a 'bullet' for each equation, and its fields, in telescope order
    ('conArgsUOrd'); a promoted constructor is the same 'UCon';
  * a @let@ is a beta redex, and a type former is a 'UNode' with a tag
    (0 for a type constructor, then function, @forall@ with 'eraseKind',
    @foreach@, coercion function, @EAbsurd@ at tag 5, and kinds at tag 6),
    with 'UBind' for a bound body and 'UNom' wrapping the two nominal
    sides of 'TCoArr' and the type inside 'KTy'.

Erasure is independent of roles: phantom dropping and newtype unfolding
happen only in representational parallel reduction ('ParRep' in
"DHCore.Dep.Par"), never in nominal parallel reduction ('ParNom').

Every binder stays, also the binder of a coercion, because the kernel has
one namespace; so erasure commutes with shift and substitution
('eraseShiftE', 'eraseSubstE'), and @erase (reflect e) = erase e@ and
@erase (unreflect t) = erase t@ ('eraseReflect', 'eraseUnreflect').

Unlike Definition C.47, erasure drops the type arguments of a constructor.
In the thesis, the case S_KPush of Lemma C.62 relates the old and the new
type arguments by the induction hypothesis on the coercion of the push, a
premise of the step. The step of the kernel is untyped ('coRight'), so it
has no such premise. Without the type arguments, a push changes nothing in
the erasure.
-}

-- | The erasure of a kind. 'KTy' wraps its type in 'UNom' so representational reduction stays nominal inside kinds.
eraseKind :: Kind -> U
eraseKind KType = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
eraseKind (KTy a) = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) [UNom (eraseTy a)]

-- | The erasure of a type. See Note [Erased terms].
eraseTy :: Ty -> U
eraseTy (TVar x) = UVar x
eraseTy (TArr a b) = UNode (Succ Zero) Zero [eraseTy a, eraseTy b]
eraseTy (TAll k b) = UNode (Succ (Succ Zero)) Zero [eraseKind k, UBind (eraseTy b)]
eraseTy (TPi a b) = UNode (Succ (Succ (Succ Zero))) Zero [eraseTy a, UBind (eraseTy b)]
eraseTy (TCoArr t1 t2 b) = UNode (Succ (Succ (Succ (Succ Zero)))) Zero [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b)]
eraseTy (TCon d ts) = UNode Zero d (eraseTys ts)
eraseTy (TPro d i _ fs) = UCon d i (eraseTys fs)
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
eraseE (ECastR e _) = eraseE e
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
eraseReflect (ECastR _ _) = Refl
eraseReflect (ECase _ _ _) = Refl
eraseReflect (ECaseR _ _ _ _ _) = Refl
eraseReflect (ELet _ _ _) = Refl
eraseReflect (EFix _ _) = Refl
eraseReflect (ETy _) = Refl
eraseReflect (EAbsurd _ _) = Refl

-- | 'eraseReflect' on a list of expressions whose tags are all 'TagTm'.
allTagTmConArgs ::
    foreach (ord :: List SlotTag) (es :: List Expr) ->
    allTagTmLen ord es :~: True ->
    eraseTys (reflects es) :~: conArgsUOrd ord [] [] es
allTagTmConArgs [] [] Refl = Refl
allTagTmConArgs (TagTm : ord) (e : es) eq = case eraseReflect e of
    Refl -> case allTagTmConArgs ord es eq of
        Refl -> Refl
allTagTmConArgs [] (_ : _) eq = case eq of {}
allTagTmConArgs (TagTm : _) [] eq = case eq of {}
allTagTmConArgs (TagTy : _) _ eq = case eq of {}
allTagTmConArgs (TagCo : _) _ eq = case eq of {}
allTagTmConArgs (TagRet : _) _ eq = case eq of {}

-- | Dispatch 'eraseReflectCon' on 'allTagTmLen'.
eraseReflectConFlag ::
    foreach (b :: Bool) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (es :: List Expr) ->
    allTagTmLen ord es :~: b ->
    eraseTy (reflectConFlag b d i ts ord es) :~: eraseE (ECon d i ts ord [] [] es)
eraseReflectConFlag True _ _ _ ord es eq = case allTagTmConArgs ord es eq of
    Refl -> Refl
eraseReflectConFlag False _ _ _ _ _ _ = Refl

-- | 'eraseReflect' for a constructor.
eraseReflectCon ::
    foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    eraseTy (reflectCon d i ts ord xs kos es) :~: eraseE (ECon d i ts ord xs kos es)
eraseReflectCon d i ts ord [] [] es = eraseReflectConFlag (allTagTmLen ord es) d i ts ord es Refl
eraseReflectCon _ _ _ _ (_ : _) _ _ = Refl
eraseReflectCon _ _ _ _ [] (_ : _) _ = Refl

-- | The erasures of the arguments of a constructor, in telescope order.
conArgsUOrd :: List SlotTag -> List Ty -> List Co -> List Expr -> List U
conArgsUOrd [] _ _ _ = []
conArgsUOrd (TagTy : ord) (x : xs) kos es = eraseTy x : conArgsUOrd ord xs kos es
conArgsUOrd (TagTy : _) [] _ _ = []
conArgsUOrd (TagCo : ord) xs (_ : kos) es = UNode Zero Zero [] : conArgsUOrd ord xs kos es
conArgsUOrd (TagCo : _) _ [] _ = []
conArgsUOrd (TagTm : ord) xs kos (e : es) = eraseE e : conArgsUOrd ord xs kos es
conArgsUOrd (TagTm : _) _ _ [] = []
conArgsUOrd (TagRet : ord) xs kos (e : es) = eraseE e : conArgsUOrd ord xs kos es
conArgsUOrd (TagRet : _) _ _ [] = []

-- | The erasure of the canonical expression of a type is its erasure.
eraseUnreflect :: foreach (t :: Ty) -> eraseE (unreflect t) :~: eraseTy t
eraseUnreflect (TVar _) = Refl
eraseUnreflect (TPro _ _ _ fs) = case conArgsUOrdTagsTmTys fs of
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

-- | Erasure of a kind commutes with a shift.
eraseShiftKind :: foreach (c :: Nat) (k :: Kind) -> eraseKind (shiftKind c k) :~: shiftU c (eraseKind k)
eraseShiftKind _ KType = Refl
eraseShiftKind c (KTy a) = case eraseShiftTy c a of
    Refl -> Refl

-- | Erasure commutes with a shift.
eraseShiftTy :: foreach (c :: Nat) (t :: Ty) -> eraseTy (shiftTy c t) :~: shiftU c (eraseTy t)
eraseShiftTy _ (TVar _) = Refl
eraseShiftTy c (TArr a b) = case eraseShiftTy c a of
    Refl -> case eraseShiftTy c b of
        Refl -> Refl
eraseShiftTy c (TAll k b) = case eraseShiftKind c k of
    Refl -> case eraseShiftTy (Succ c) b of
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
eraseShiftTy c (TPro _ _ _ fs) = case eraseShiftTys c fs of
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
eraseShiftE c (ECastR e _) = eraseShiftE c e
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
shiftConArgsUOrd c (TagRet : ord) xs kos (e : es) = case eraseShiftE c e of
    Refl -> case shiftConArgsUOrd c ord xs kos es of
        Refl -> Refl
shiftConArgsUOrd _ (TagRet : _) _ _ [] = Refl

-- | 'eraseShiftE' on each expression of a list.
eraseShiftEs :: foreach (c :: Nat) (es :: List Expr) -> eraseEs (shiftEs c es) :~: shiftUs c (eraseEs es)
eraseShiftEs _ [] = Refl
eraseShiftEs c (e : es) = case eraseShiftE c e of
    Refl -> case eraseShiftEs c es of
        Refl -> Refl

-- | Erasure of a kind commutes with a coherent substitution.
eraseSubstKind ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (k :: Kind) ->
    eraseKind (substKind c (cohRepl k0 e0) k) :~: substU c (eraseE e0) (eraseKind k)
eraseSubstKind _ _ _ KType = Refl
eraseSubstKind c k0 e0 (KTy a) = case eraseSubstTy c k0 e0 a of
    Refl -> Refl

-- | Erasure commutes with a coherent substitution.
eraseSubstTy ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (t :: Ty) ->
    eraseTy (substTy c (cohRepl k0 e0) t) :~: substU c (eraseE e0) (eraseTy t)
eraseSubstTy c k0 e0 (TVar x) = eraseVarTy k0 e0 (thick c x)
eraseSubstTy c k0 e0 (TArr a b) = case eraseSubstTy c k0 e0 a of
    Refl -> case eraseSubstTy c k0 e0 b of
        Refl -> Refl
eraseSubstTy c k0 e0 (TAll k b) = case shiftCohRepl Zero k0 e0 of
    Refl -> case eraseSubstKind c k0 e0 k of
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
eraseSubstTy c k0 e0 (TPro _ _ _ fs) = case eraseSubstTys c k0 e0 fs of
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
eraseSubstE c k0 e0 (ECastR e _) = eraseSubstE c k0 e0 e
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
substConArgsUOrd c k0 e0 (TagRet : ord) xs kos (e : es) = case eraseSubstE c k0 e0 e of
    Refl -> case substConArgsUOrd c k0 e0 ord xs kos es of
        Refl -> Refl
substConArgsUOrd _ _ _ (TagRet : _) _ _ [] = Refl

-- | Erasure of 'nthTy' matches 'nthU' on 'eraseTys'.
eraseNthTy :: foreach (ts :: List Ty) (p :: Nat) -> eraseTy (nthTy ts p) :~: nthU (eraseTys ts) p
eraseNthTy [] _ = Refl
eraseNthTy (_ : _) Zero = Refl
eraseNthTy (_ : ts) (Succ p) = eraseNthTy ts p

-- | Erasure commutes with 'substParamsKind' for any 'TTm'-free kind.
eraseSubstParamsKind ::
    foreach (ts :: List Ty) (k :: Kind) ->
    NoTmKind k ->
    eraseKind (substParamsKind ts k) :~: substParamsU (eraseTys ts) (eraseKind k)
eraseSubstParamsKind _ KType NoTmKType = Refl
eraseSubstParamsKind ts (KTy a) (NoTmKTy na) = case eraseSubstParams ts a na of
    Refl -> Refl

-- | Erasure commutes with 'substParams' for any 'TTm'-free type.
eraseSubstParams ::
    foreach (ts :: List Ty) (t :: Ty) ->
    NoTmTy t ->
    eraseTy (substParams ts t) :~: substParamsU (eraseTys ts) (eraseTy t)
eraseSubstParams ts (TVar p) NoTmVar = eraseNthTy ts p
eraseSubstParams ts (TArr a b) (NoTmArr na nb) = case eraseSubstParams ts a na of
    Refl -> case eraseSubstParams ts b nb of
        Refl -> Refl
eraseSubstParams ts (TAll k b) (NoTmAll nk nb) = case eraseSubstParamsKind ts k nk of
    Refl -> case eraseSubstParams (TVar Zero : shiftTys Zero ts) b nb of
        Refl -> case eraseShiftTys Zero ts of
            Refl -> Refl
eraseSubstParams ts (TPi a b) (NoTmPi na nb) = case eraseSubstParams ts a na of
    Refl -> case eraseSubstParams (TVar Zero : shiftTys Zero ts) b nb of
        Refl -> case eraseShiftTys Zero ts of
            Refl -> Refl
eraseSubstParams ts (TCoArr t1 t2 b) (NoTmCoArr n1 n2 nb) = case eraseSubstParams ts t1 n1 of
    Refl -> case eraseSubstParams ts t2 n2 of
        Refl -> case eraseSubstParams (TVar Zero : shiftTys Zero ts) b nb of
            Refl -> case eraseShiftTys Zero ts of
                Refl -> Refl
eraseSubstParams ts (TCon _ us) (NoTmCon nus) = case eraseSubstParamsList ts us nus of
    Refl -> Refl
eraseSubstParams ts (TPro _ _ _ fs) (NoTmPro _ nfs) = case eraseSubstParamsList ts fs nfs of
    Refl -> Refl

-- | 'eraseSubstParams' on a list of 'TTm'-free types.
eraseSubstParamsList ::
    foreach (ts :: List Ty) (us :: List Ty) ->
    NoTmTys us ->
    eraseTys (substParamsList ts us) :~: substParamsUs (eraseTys ts) (eraseTys us)
eraseSubstParamsList _ [] NoTmNil = Refl
eraseSubstParamsList ts (u : us) (NoTmCons nu nus) = case eraseSubstParams ts u nu of
    Refl -> case eraseSubstParamsList ts us nus of
        Refl -> Refl

-- | Erasure of 'instTy' matches 'substU'.
eraseInstTy ::
    foreach (b :: Ty) (t :: Ty) ->
    eraseTy (instTy b t) :~: substU Zero (eraseTy t) (eraseTy b)
eraseInstTy b t = case eraseSubstTy Zero (CoRefl (TCon Zero [])) (unreflect t) b of
    Refl -> case eraseUnreflect t of
        Refl -> Refl

-- | Erasure of 'instTm' matches 'substU'.
eraseInstTm ::
    foreach (b :: Ty) (e :: Expr) ->
    eraseTy (instTm b e) :~: substU Zero (eraseE e) (eraseTy b)
eraseInstTm b e = eraseSubstTy Zero (CoRefl (TCon Zero [])) e b

-- | Erasure of 'instCo' matches 'substU' with bullet.
eraseInstCo ::
    foreach (b :: Ty) (co :: Co) ->
    eraseTy (instCo b co) :~: substU Zero (UNode Zero Zero []) (eraseTy b)
eraseInstCo b co = eraseSubstTy Zero co (ETy (TCon Zero [])) b

-- | The erasure of an application to expressions.
eraseApplyArgs :: foreach (f :: Expr) (es :: List Expr) -> eraseE (applyArgs f es) :~: applyU (eraseE f) (eraseEs es)
eraseApplyArgs _ [] = Refl
eraseApplyArgs f (e : es) = eraseApplyArgs (EApp f e) es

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
eraseApplyOrd (TagRet : ord) f xs kos (e : es) = eraseApplyOrd ord (EApp f e) xs kos es
eraseApplyOrd (TagRet : _) _ _ _ [] = Refl

-- | The erasure of an alternative at its position.
eraseLookup :: foreach (alts :: List Expr) -> Lookup alts i alt -> nthU (eraseEs alts) i :~: eraseE alt
eraseLookup (_ : _) LHere = Refl
eraseLookup (_ : alts) (LThere l) = eraseLookup alts l
eraseLookup [] l = case l of {}

-- | The erasure of a type at its position in a list.
lookupErase :: Lookup ts k t -> nthU (eraseTys ts) k :~: eraseTy t
lookupErase LHere = Refl
lookupErase (LThere l) = lookupErase l

-- | The erasure of the type of a call at the canonical expressions of types.
callErase ::
    foreach (f :: Expr) (ts :: List Ty) ->
    eraseTy (reflect (applyArgs f (unreflects ts))) :~: applyU (eraseE f) (eraseTys ts)
callErase f ts = case eraseReflect (applyArgs f (unreflects ts)) of
    Refl -> case eraseApplyArgs f (unreflects ts) of
        Refl -> case eraseUnreflects ts of
            Refl -> Refl

-- | The pushed coercions at no coercions are no coercions.
pushKosOrdNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    pushKosOrd ord j co xs k [] es kos0 es0 :~: []
pushKosOrdNil [] _ _ _ _ _ _ _ = Refl
pushKosOrdNil (TagTy : ord) j co xs k es kos0 es0 = pushKosOrdNil ord j co xs k es kos0 es0
pushKosOrdNil (TagCo : ord) j co xs k es kos0 es0 = pushKosOrdNil ord j co xs (Succ (Succ k)) es kos0 es0
pushKosOrdNil (TagTm : ord) j co xs k (_ : es) kos0 es0 = pushKosOrdNil ord j co xs (Succ k) es kos0 es0
pushKosOrdNil (TagTm : ord) j co xs k [] kos0 es0 = pushKosOrdNil ord j co xs (Succ k) [] kos0 es0
pushKosOrdNil (TagRet : ord) j co xs k (_ : es) kos0 es0 = pushKosOrdNil ord j co xs (Succ k) es kos0 es0
pushKosOrdNil (TagRet : ord) j co xs k [] kos0 es0 = pushKosOrdNil ord j co xs (Succ k) [] kos0 es0

-- | The pushed fields at no fields are no fields.
pushEsOrdNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (kos0 :: List Co) (es0 :: List Expr) ->
    pushEsOrd ord j co xs k kos [] kos0 es0 :~: []
pushEsOrdNil [] _ _ _ _ _ _ _ = Refl
pushEsOrdNil (TagTy : ord) j co xs k kos kos0 es0 = pushEsOrdNil ord j co xs k kos kos0 es0
pushEsOrdNil (TagCo : ord) j co xs k (_ : kos) kos0 es0 = pushEsOrdNil ord j co xs (Succ (Succ k)) kos kos0 es0
pushEsOrdNil (TagCo : ord) j co xs k [] kos0 es0 = pushEsOrdNil ord j co xs (Succ (Succ k)) [] kos0 es0
pushEsOrdNil (TagTm : ord) j co xs k kos kos0 es0 = pushEsOrdNil ord j co xs (Succ k) kos kos0 es0
pushEsOrdNil (TagRet : ord) j co xs k kos kos0 es0 = pushEsOrdNil ord j co xs (Succ k) kos kos0 es0

-- | The representationally pushed coercions at no coercions are no coercions.
pushKosOrdRNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    pushKosOrdR ord j rco xs k [] es kos0 es0 :~: []
pushKosOrdRNil [] _ _ _ _ _ _ _ = Refl
pushKosOrdRNil (TagTy : ord) j rco xs k es kos0 es0 = pushKosOrdRNil ord j rco xs k es kos0 es0
pushKosOrdRNil (TagCo : ord) j rco xs k es kos0 es0 = pushKosOrdRNil ord j rco xs (Succ (Succ k)) es kos0 es0
pushKosOrdRNil (TagTm : ord) j rco xs k (_ : es) kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) es kos0 es0
pushKosOrdRNil (TagTm : ord) j rco xs k [] kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) [] kos0 es0
pushKosOrdRNil (TagRet : ord) j rco xs k (_ : es) kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) es kos0 es0
pushKosOrdRNil (TagRet : ord) j rco xs k [] kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) [] kos0 es0

-- | The representationally pushed fields at no fields are no fields.
pushEsOrdRNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List Co) (kos0 :: List Co) (es0 :: List Expr) ->
    pushEsOrdR ord j rco xs k kos [] kos0 es0 :~: []
pushEsOrdRNil [] _ _ _ _ _ _ _ = Refl
pushEsOrdRNil (TagTy : ord) j rco xs k kos kos0 es0 = pushEsOrdRNil ord j rco xs k kos kos0 es0
pushEsOrdRNil (TagCo : ord) j rco xs k (_ : kos) kos0 es0 = pushEsOrdRNil ord j rco xs (Succ (Succ k)) kos kos0 es0
pushEsOrdRNil (TagCo : ord) j rco xs k [] kos0 es0 = pushEsOrdRNil ord j rco xs (Succ (Succ k)) [] kos0 es0
pushEsOrdRNil (TagTm : ord) j rco xs k kos kos0 es0 = pushEsOrdRNil ord j rco xs (Succ k) kos kos0 es0
pushEsOrdRNil (TagRet : ord) j rco xs k kos kos0 es0 = pushEsOrdRNil ord j rco xs (Succ k) kos kos0 es0

-- | Erasure of telescope environment entries is unchanged by nominal push.
eraseEnvTysPush ::
    foreach (slots :: List Slot) (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    eraseTys (envTys slots xs es)
        :~: eraseTys (envTys slots xs (pushEsOrd (slotOrder slots) j co xs0 k kos es kos0 es0))
eraseEnvTysPush [] _ _ _ _ _ _ _ _ _ = Refl
eraseEnvTysPush (SEx _ : slots) j co xs0 k kos0 es0 (_ : xs) kos es =
    case eraseEnvTysPush slots j co xs0 k kos0 es0 xs kos es of
        Refl -> Refl
eraseEnvTysPush (SEx _ : _) _ _ _ _ _ _ [] _ _ = Refl
eraseEnvTysPush (SEq _ : slots) j co xs0 k kos0 es0 xs (_ : kos) es =
    eraseEnvTysPush slots j co xs0 (Succ (Succ k)) kos0 es0 xs kos es
eraseEnvTysPush (SEq _ : slots) j co xs0 k kos0 es0 xs [] es =
    eraseEnvTysPush slots j co xs0 (Succ (Succ k)) kos0 es0 xs [] es
eraseEnvTysPush (SField _ : slots) j co xs0 k kos0 es0 xs kos (_ : es) =
    eraseEnvTysPush slots j co xs0 (Succ k) kos0 es0 xs kos es
eraseEnvTysPush (SField _ : slots) j co xs0 k kos0 es0 _ kos [] =
    case pushEsOrdNil (slotOrder slots) j co xs0 (Succ k) kos kos0 es0 of
        Refl -> Refl
eraseEnvTysPush (SRField _ : slots) j co xs0 k kos0 es0 xs kos (e : es) =
    case eraseReflect e of
        Refl -> case eraseEnvTysPush slots j co xs0 (Succ k) kos0 es0 xs kos es of
            Refl -> Refl
eraseEnvTysPush (SRField _ : slots) j co xs0 k kos0 es0 _ kos [] =
    case pushEsOrdNil (slotOrder slots) j co xs0 (Succ k) kos kos0 es0 of
        Refl -> Refl

-- | Erasure of telescope environment entries is unchanged by representational push.
eraseEnvTysPushR ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    eraseTys (envTys slots xs es)
        :~: eraseTys (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs0 k kos es kos0 es0))
eraseEnvTysPushR [] _ _ _ _ _ _ _ _ _ = Refl
eraseEnvTysPushR (SEx _ : slots) j rco xs0 k kos0 es0 (_ : xs) kos es =
    case eraseEnvTysPushR slots j rco xs0 k kos0 es0 xs kos es of
        Refl -> Refl
eraseEnvTysPushR (SEx _ : _) _ _ _ _ _ _ [] _ _ = Refl
eraseEnvTysPushR (SEq _ : slots) j rco xs0 k kos0 es0 xs (_ : kos) es =
    eraseEnvTysPushR slots j rco xs0 (Succ (Succ k)) kos0 es0 xs kos es
eraseEnvTysPushR (SEq _ : slots) j rco xs0 k kos0 es0 xs [] es =
    eraseEnvTysPushR slots j rco xs0 (Succ (Succ k)) kos0 es0 xs [] es
eraseEnvTysPushR (SField _ : slots) j rco xs0 k kos0 es0 xs kos (_ : es) =
    eraseEnvTysPushR slots j rco xs0 (Succ k) kos0 es0 xs kos es
eraseEnvTysPushR (SField _ : slots) j rco xs0 k kos0 es0 _ kos [] =
    case pushEsOrdRNil (slotOrder slots) j rco xs0 (Succ k) kos kos0 es0 of
        Refl -> Refl
eraseEnvTysPushR (SRField _ : slots) j rco xs0 k kos0 es0 xs kos (e : es) =
    case eraseReflect e of
        Refl -> case eraseEnvTysPushR slots j rco xs0 (Succ k) kos0 es0 xs kos es of
            Refl -> Refl
eraseEnvTysPushR (SRField _ : slots) j rco xs0 k kos0 es0 _ kos [] =
    case pushEsOrdRNil (slotOrder slots) j rco xs0 (Succ k) kos kos0 es0 of
        Refl -> Refl

-- | Append two lists of erased terms.
appendUs :: List U -> List U -> List U
appendUs [] vs = vs
appendUs (u : us) vs = u : appendUs us vs

-- | Erasure commutes with 'appendTys'.
eraseAppendTys :: foreach (us :: List Ty) (vs :: List Ty) -> eraseTys (appendTys us vs) :~: appendUs (eraseTys us) (eraseTys vs)
eraseAppendTys [] _ = Refl
eraseAppendTys (_ : us) vs = case eraseAppendTys us vs of
    Refl -> Refl
