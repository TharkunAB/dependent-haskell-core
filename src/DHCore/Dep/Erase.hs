{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Coercion and phantom-argument erasure for the consistency proof of the
second kernel. See Note [Erased terms].
-}
module DHCore.Dep.Erase (
    kindTag (..),
    kindTagInj (..),
    eraseRoleArg (..),
    eraseRoleArgs (..),
    eraseTy (..),
    eraseTys (..),
    eraseE (..),
    eraseEs (..),
    bullets (..),
    newDefDecl (..),
    newDefs (..),
    lookupNewDef (..),
    lookupDataDef (..),
    TyRoleLen (..),
    kargsRoleLen (..),
    eraseSubstParams (..),
    eraseReflect (..),
    eraseUnreflect (..),
    eraseUnreflects (..),
    eraseApplyArgs (..),
    conArgsUOrd (..),
    eraseShiftTy (..),
    eraseShiftTys (..),
    eraseShiftRoleArgs (..),
    eraseShiftE (..),
    eraseSubstTy (..),
    eraseSubstE (..),
    eraseSubstTys (..),
    composeNotPhant (..),
    pushEsOrdRNil (..),
    stepPar (..),
) where

import DHCore.Dep.Context (Got (..), lookupVal)
import DHCore.Dep.Par
import DHCore.Dep.Roles (NotPhant (..), notPhantGe, rolesOfLookup)
import DHCore.Dep.Sig (Decl (..), Role (..), RoleTable, composeRole (..), rolesOf (..))
import DHCore.Dep.Step
import DHCore.Dep.StepLemmas (AppBeta (..), CaseHit (..), CaseRHit (..), CastPush (..), CastRPush (..), CoAppBeta (..), TAppBeta (..), shiftCohRepl)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (KArgs (..), Lookup (..), RoleArgs (..), RoleLen (..), RoleTy (..), RoleTys (..), Sig)
import DHCore.Dep.Untyped
import DHCore.Type (thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Erased terms]
~~~~~~~~~~~~~~~~~~~~~~
The parallel rewrite relation of the thesis works on types without their
coercions (Definition C.47, coercion erasure). Here erasure also removes
the type annotations and phantom type-constructor arguments, so one syntax
'U' holds the erasure of types and of expressions:

  * a cast is its body, and a coercion is the constant 'bullet' (the
    erasure of 'junkTy');
  * a lambda of any kind is 'ULam', a type application applies the erased
    type, and a coercion application applies 'bullet';
  * a constructor drops its type arguments and keeps its existential types,
    a 'bullet' for each equation, and its fields, in telescope order
    ('conArgsUOrd'); a promoted constructor is the same 'UCon';
  * a @let@ is a beta redex, and a type former is a 'UNode' with a tag
    (0 for a type constructor, then function, @forall@ with 'kindTag',
    @foreach@, coercion function, @EAbsurd@ at tag 5, and phantom type
    argument at tag 6), with 'UBind' for a bound body;
  * a phantom argument of @TCon d ts@ (according to @rt :: RoleTable@)
    erases to tag 6 ('eraseRoleArg'), which never triggers 'PNew'.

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

-- | Tag of a kind in an erased 'TAll' node.
kindTag :: Kind -> Nat
kindTag KType = Zero
kindTag (KIdx d) = Succ d

-- | 'kindTag' is injective.
kindTagInj :: foreach (k1 :: Kind) (k2 :: Kind) -> kindTag k1 :~: kindTag k2 -> k1 :~: k2
kindTagInj KType KType Refl = Refl
kindTagInj (KIdx _) (KIdx _) Refl = Refl
kindTagInj KType (KIdx _) eq = case eq of {}
kindTagInj (KIdx _) KType eq = case eq of {}

-- | Erase one argument of a type constructor according to its role.
eraseRoleArg :: RoleTable -> Role -> Ty -> U
eraseRoleArg _ RPhant _ = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
eraseRoleArg rt RRep t = eraseTy rt t
eraseRoleArg rt RNom t = eraseTy rt t

{- | Erase the type arguments of a type constructor according to its roles.
Matching @[]@ on the type list first ensures @eraseTy rt (TCon Zero [])@
reduces to @UNode Zero Zero []@ even when @rt@ is abstract.
-}
eraseRoleArgs :: RoleTable -> List Role -> List Ty -> List U
eraseRoleArgs _ _ [] = []
eraseRoleArgs rt [] (t : ts) = eraseTy rt t : eraseTys rt ts
eraseRoleArgs rt (r : rs) (t : ts) = eraseRoleArg rt r t : eraseRoleArgs rt rs ts

-- | The erasure of a type under role table @rt@. See Note [Erased terms].
eraseTy :: RoleTable -> Ty -> U
eraseTy _ (TVar x) = UVar x
eraseTy rt (TArr a b) = UNode (Succ Zero) Zero (eraseTy rt a : eraseTy rt b : [])
eraseTy rt (TAll k b) = UNode (Succ (Succ Zero)) (kindTag k) (UBind (eraseTy rt b) : [])
eraseTy rt (TPi a b) = UNode (Succ (Succ (Succ Zero))) Zero (eraseTy rt a : UBind (eraseTy rt b) : [])
eraseTy rt (TCoArr t1 t2 b) = UNode (Succ (Succ (Succ (Succ Zero)))) Zero (eraseTy rt t1 : eraseTy rt t2 : UBind (eraseTy rt b) : [])
eraseTy rt (TCon d ts) = UNode Zero d (eraseRoleArgs rt (rolesOf rt d) ts)
eraseTy rt (TPro d i ts) = UCon d i (eraseTys rt ts)
eraseTy rt (TTm e) = eraseE rt e

-- | 'eraseTy' on each type of a list.
eraseTys :: RoleTable -> List Ty -> List U
eraseTys _ [] = []
eraseTys rt (t : ts) = eraseTy rt t : eraseTys rt ts

-- | The erasure of an expression under role table @rt@. See Note [Erased terms].
eraseE :: RoleTable -> Expr -> U
eraseE _ (EVar x) = UVar x
eraseE rt (ELam _ b) = ULam (eraseE rt b)
eraseE rt (ELamR _ b) = ULam (eraseE rt b)
eraseE rt (EApp f a) = UApp (eraseE rt f) (eraseE rt a)
eraseE rt (ETLam _ b) = ULam (eraseE rt b)
eraseE rt (ETApp e t) = UApp (eraseE rt e) (eraseTy rt t)
eraseE rt (ECoLam _ _ b) = ULam (eraseE rt b)
eraseE rt (ECoApp f _) = UApp (eraseE rt f) (UNode Zero Zero [])
eraseE rt (ECast e _) = eraseE rt e
eraseE rt (ECastR e _) = eraseE rt e
eraseE rt (ECon d i _ ord xs kos es) = UCon d i (conArgsUOrd rt ord xs kos es)
eraseE rt (ECase e _ alts) = UCase (eraseE rt e) (eraseEs rt alts)
eraseE rt (ECaseR _ e _ _ alts) = UCaseR (eraseE rt e) (eraseEs rt alts)
eraseE rt (ELet _ a b) = UApp (ULam (eraseE rt b)) (eraseE rt a)
eraseE rt (EFix _ e) = UFix (eraseE rt e)
eraseE rt (ETy t) = eraseTy rt t
eraseE _ (EAbsurd _ _) = UNode (Succ (Succ (Succ (Succ (Succ Zero))))) Zero []

-- | 'eraseE' on each expression of a list.
eraseEs :: RoleTable -> List Expr -> List U
eraseEs _ [] = []
eraseEs rt (e : es) = eraseE rt e : eraseEs rt es

-- | A 'bullet' for each coercion of a list.
bullets :: List Co -> List U
bullets [] = []
bullets (_ : kos) = UNode Zero Zero [] : bullets kos

-- | Erased newtype body for one declaration: @Just@ for a newtype, @Nothing@ for a datatype.
newDefDecl :: RoleTable -> Decl -> Maybe U
newDefDecl _ (MkDecl _ _) = Nothing
newDefDecl rt (MkNewDecl _ rep) = Just (eraseTy rt rep)

-- | Erased newtype bodies of a signature under role table @rt@.
newDefs :: Sig -> RoleTable -> NewDefs
newDefs [] _ = []
newDefs (decl : sig) rt = newDefDecl rt decl : newDefs sig rt

-- | Lookup of a newtype in 'newDefs' gives its erased representation.
lookupNewDef ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    Lookup sig d (MkNewDecl ks rep) ->
    Lookup (newDefs sig rt) d (Just (eraseTy rt rep))
lookupNewDef [] _ l = case l of {}
lookupNewDef (decl : sig) rt l = case l of
    Here -> case decl of
        MkNewDecl _ _ -> Here
    There l' -> There (lookupNewDef sig rt l')

-- | Lookup of an algebraic datatype in 'newDefs' gives 'Nothing'.
lookupDataDef ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup (newDefs sig rt) d Nothing
lookupDataDef [] _ l = case l of {}
lookupDataDef (decl : sig) rt l = case l of
    Here -> case decl of
        MkDecl _ _ -> Here
    There l' -> There (lookupDataDef sig rt l')

-- | The erasure of the type form of an expression is its erasure.
eraseReflect :: foreach (rt :: RoleTable) (e :: Expr) -> eraseTy rt (reflect e) :~: eraseE rt e
eraseReflect _ (EVar _) = Refl
eraseReflect rt (ECon d i ts ord xs kos es) = eraseReflectCon rt d i ts ord xs kos es
eraseReflect _ (ELam _ _) = Refl
eraseReflect _ (ELamR _ _) = Refl
eraseReflect _ (EApp _ _) = Refl
eraseReflect _ (ETLam _ _) = Refl
eraseReflect _ (ETApp _ _) = Refl
eraseReflect _ (ECoLam _ _ _) = Refl
eraseReflect _ (ECoApp _ _) = Refl
eraseReflect _ (ECast _ _) = Refl
eraseReflect _ (ECastR _ _) = Refl
eraseReflect _ (ECase _ _ _) = Refl
eraseReflect _ (ECaseR _ _ _ _ _) = Refl
eraseReflect _ (ELet _ _ _) = Refl
eraseReflect _ (EFix _ _) = Refl
eraseReflect _ (ETy _) = Refl
eraseReflect _ (EAbsurd _ _) = Refl

-- | 'eraseReflect' for a constructor.
eraseReflectCon ::
    foreach (rt :: RoleTable) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    eraseTy rt (reflectCon d i ts ord xs kos es) :~: eraseE rt (ECon d i ts ord xs kos es)
eraseReflectCon rt _ _ [] ord [] [] es = case eraseReflectFieldsU rt ord es of
    Refl -> Refl
eraseReflectCon _ _ _ (_ : _) _ _ _ _ = Refl
eraseReflectCon _ _ _ [] _ (_ : _) _ _ = Refl
eraseReflectCon _ _ _ [] _ [] (_ : _) _ = Refl

-- | The erasures of the arguments of a constructor, in telescope order.
conArgsUOrd :: RoleTable -> List SlotTag -> List Ty -> List Co -> List Expr -> List U
conArgsUOrd _ [] _ _ _ = []
conArgsUOrd rt (TagTy : ord) (x : xs) kos es = eraseTy rt x : conArgsUOrd rt ord xs kos es
conArgsUOrd _ (TagTy : _) [] _ _ = []
conArgsUOrd rt (TagCo : ord) xs (_ : kos) es = UNode Zero Zero [] : conArgsUOrd rt ord xs kos es
conArgsUOrd _ (TagCo : _) _ [] _ = []
conArgsUOrd rt (TagTm : ord) xs kos (e : es) = eraseE rt e : conArgsUOrd rt ord xs kos es
conArgsUOrd _ (TagTm : _) _ _ [] = []

-- | The erasures of the forms at the field tags of a telescope.
eraseReflectFieldsU ::
    foreach (rt :: RoleTable) (ord :: List SlotTag) (es :: List Expr) ->
    eraseTys rt (reflectFields ord es) :~: conArgsUOrd rt ord [] [] es
eraseReflectFieldsU _ [] [] = Refl
eraseReflectFieldsU _ [] (_ : _) = Refl
eraseReflectFieldsU _ (TagTy : _) _ = Refl
eraseReflectFieldsU _ (TagCo : _) _ = Refl
eraseReflectFieldsU _ (TagTm : _) [] = Refl
eraseReflectFieldsU rt (TagTm : ord) (e : es) = case eraseReflect rt e of
    Refl -> case eraseReflectFieldsU rt ord es of
        Refl -> Refl

-- | 'eraseReflect' on each expression of a list.
eraseReflects :: foreach (rt :: RoleTable) (es :: List Expr) -> eraseTys rt (reflects es) :~: eraseEs rt es
eraseReflects _ [] = Refl
eraseReflects rt (e : es) = case eraseReflect rt e of
    Refl -> case eraseReflects rt es of
        Refl -> Refl

-- | The erasure of the canonical expression of a type is its erasure.
eraseUnreflect :: foreach (rt :: RoleTable) (t :: Ty) -> eraseE rt (unreflect t) :~: eraseTy rt t
eraseUnreflect _ (TVar _) = Refl
eraseUnreflect rt (TPro _ _ ts) = case conArgsUOrdTagsTmTys rt ts of
    Refl -> Refl
eraseUnreflect _ (TTm _) = Refl
eraseUnreflect _ (TArr _ _) = Refl
eraseUnreflect _ (TAll _ _) = Refl
eraseUnreflect _ (TPi _ _) = Refl
eraseUnreflect _ (TCoArr _ _ _) = Refl
eraseUnreflect _ (TCon _ _) = Refl

-- | 'eraseUnreflect' on each type of a list.
eraseUnreflects :: foreach (rt :: RoleTable) (ts :: List Ty) -> eraseEs rt (unreflects ts) :~: eraseTys rt ts
eraseUnreflects _ [] = Refl
eraseUnreflects rt (t : ts) = case eraseUnreflect rt t of
    Refl -> case eraseUnreflects rt ts of
        Refl -> Refl

-- | The arguments at the field tags of the canonical expressions of types.
conArgsUOrdTagsTmTys ::
    foreach (rt :: RoleTable) (ts :: List Ty) ->
    conArgsUOrd rt (tagsTmTys ts) [] [] (unreflects ts) :~: eraseTys rt ts
conArgsUOrdTagsTmTys _ [] = Refl
conArgsUOrdTagsTmTys rt (t : ts) = case eraseUnreflect rt t of
    Refl -> case conArgsUOrdTagsTmTys rt ts of
        Refl -> Refl

-- | 'eraseShiftTy' on one role-tagged argument.
eraseShiftRoleArg ::
    foreach (rt :: RoleTable) (c :: Nat) (r :: Role) (t :: Ty) ->
    eraseRoleArg rt r (shiftTy c t) :~: shiftU c (eraseRoleArg rt r t)
eraseShiftRoleArg _ _ RPhant _ = Refl
eraseShiftRoleArg rt c RRep t = eraseShiftTy rt c t
eraseShiftRoleArg rt c RNom t = eraseShiftTy rt c t

-- | 'eraseShiftTy' on role-tagged arguments.
eraseShiftRoleArgs ::
    foreach (rt :: RoleTable) (c :: Nat) (rs :: List Role) (ts :: List Ty) ->
    eraseRoleArgs rt rs (shiftTys c ts) :~: shiftUs c (eraseRoleArgs rt rs ts)
eraseShiftRoleArgs _ _ _ [] = Refl
eraseShiftRoleArgs rt c [] (t : ts) = case eraseShiftTy rt c t of
    Refl -> case eraseShiftTys rt c ts of
        Refl -> Refl
eraseShiftRoleArgs rt c (r : rs) (t : ts) = case eraseShiftRoleArg rt c r t of
    Refl -> case eraseShiftRoleArgs rt c rs ts of
        Refl -> Refl

-- | Erasure commutes with a shift.
eraseShiftTy :: foreach (rt :: RoleTable) (c :: Nat) (t :: Ty) -> eraseTy rt (shiftTy c t) :~: shiftU c (eraseTy rt t)
eraseShiftTy _ _ (TVar _) = Refl
eraseShiftTy rt c (TArr a b) = case eraseShiftTy rt c a of
    Refl -> case eraseShiftTy rt c b of
        Refl -> Refl
eraseShiftTy rt c (TAll _ b) = case eraseShiftTy rt (Succ c) b of
    Refl -> Refl
eraseShiftTy rt c (TPi a b) = case eraseShiftTy rt c a of
    Refl -> case eraseShiftTy rt (Succ c) b of
        Refl -> Refl
eraseShiftTy rt c (TCoArr t1 t2 b) = case eraseShiftTy rt c t1 of
    Refl -> case eraseShiftTy rt c t2 of
        Refl -> case eraseShiftTy rt (Succ c) b of
            Refl -> Refl
eraseShiftTy rt c (TCon d ts) = case eraseShiftRoleArgs rt c (rolesOf rt d) ts of
    Refl -> Refl
eraseShiftTy rt c (TPro _ _ ts) = case eraseShiftTys rt c ts of
    Refl -> Refl
eraseShiftTy rt c (TTm e) = eraseShiftE rt c e

-- | 'eraseShiftTy' on each type of a list.
eraseShiftTys :: foreach (rt :: RoleTable) (c :: Nat) (ts :: List Ty) -> eraseTys rt (shiftTys c ts) :~: shiftUs c (eraseTys rt ts)
eraseShiftTys _ _ [] = Refl
eraseShiftTys rt c (t : ts) = case eraseShiftTy rt c t of
    Refl -> case eraseShiftTys rt c ts of
        Refl -> Refl

-- | 'eraseShiftTy' for an expression.
eraseShiftE :: foreach (rt :: RoleTable) (c :: Nat) (e :: Expr) -> eraseE rt (shiftE c e) :~: shiftU c (eraseE rt e)
eraseShiftE _ _ (EVar _) = Refl
eraseShiftE rt c (ELam _ b) = case eraseShiftE rt (Succ c) b of
    Refl -> Refl
eraseShiftE rt c (ELamR _ b) = case eraseShiftE rt (Succ c) b of
    Refl -> Refl
eraseShiftE rt c (EApp f a) = case eraseShiftE rt c f of
    Refl -> case eraseShiftE rt c a of
        Refl -> Refl
eraseShiftE rt c (ETLam _ b) = case eraseShiftE rt (Succ c) b of
    Refl -> Refl
eraseShiftE rt c (ETApp e t) = case eraseShiftE rt c e of
    Refl -> case eraseShiftTy rt c t of
        Refl -> Refl
eraseShiftE rt c (ECoLam _ _ b) = case eraseShiftE rt (Succ c) b of
    Refl -> Refl
eraseShiftE rt c (ECoApp f _) = case eraseShiftE rt c f of
    Refl -> Refl
eraseShiftE rt c (ECast e _) = eraseShiftE rt c e
eraseShiftE rt c (ECastR e _) = eraseShiftE rt c e
eraseShiftE rt c (ECon _ _ _ ord xs kos es) = case shiftConArgsUOrd rt c ord xs kos es of
    Refl -> Refl
eraseShiftE rt c (ECase e _ alts) = case eraseShiftE rt c e of
    Refl -> case eraseShiftEs rt c alts of
        Refl -> Refl
eraseShiftE rt c (ECaseR _ e _ _ alts) = case eraseShiftE rt c e of
    Refl -> case eraseShiftEs rt c alts of
        Refl -> Refl
eraseShiftE rt c (ELet _ a b) = case eraseShiftE rt c a of
    Refl -> case eraseShiftE rt (Succ c) b of
        Refl -> Refl
eraseShiftE rt c (EFix _ e) = case eraseShiftE rt (Succ c) e of
    Refl -> Refl
eraseShiftE rt c (ETy t) = eraseShiftTy rt c t
eraseShiftE _ _ (EAbsurd _ _) = Refl

-- | A shift moves into the erasures of the arguments of a constructor.
shiftConArgsUOrd ::
    foreach (rt :: RoleTable) (c :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    conArgsUOrd rt ord (shiftTys c xs) (shiftCos c kos) (shiftEs c es) :~: shiftUs c (conArgsUOrd rt ord xs kos es)
shiftConArgsUOrd _ _ [] _ _ _ = Refl
shiftConArgsUOrd rt c (TagTy : ord) (x : xs) kos es = case eraseShiftTy rt c x of
    Refl -> case shiftConArgsUOrd rt c ord xs kos es of
        Refl -> Refl
shiftConArgsUOrd _ _ (TagTy : _) [] _ _ = Refl
shiftConArgsUOrd rt c (TagCo : ord) xs (_ : kos) es = case shiftConArgsUOrd rt c ord xs kos es of
    Refl -> Refl
shiftConArgsUOrd _ _ (TagCo : _) _ [] _ = Refl
shiftConArgsUOrd rt c (TagTm : ord) xs kos (e : es) = case eraseShiftE rt c e of
    Refl -> case shiftConArgsUOrd rt c ord xs kos es of
        Refl -> Refl
shiftConArgsUOrd _ _ (TagTm : _) _ _ [] = Refl

-- | 'eraseShiftE' on each expression of a list.
eraseShiftEs :: foreach (rt :: RoleTable) (c :: Nat) (es :: List Expr) -> eraseEs rt (shiftEs c es) :~: shiftUs c (eraseEs rt es)
eraseShiftEs _ _ [] = Refl
eraseShiftEs rt c (e : es) = case eraseShiftE rt c e of
    Refl -> case eraseShiftEs rt c es of
        Refl -> Refl

-- | 'eraseSubstTy' on one role-tagged argument.
eraseSubstRoleArg ::
    foreach (rt :: RoleTable) (c :: Nat) (k0 :: Co) (e0 :: Expr) (r :: Role) (t :: Ty) ->
    eraseRoleArg rt r (substTy c (cohRepl k0 e0) t) :~: substU c (eraseE rt e0) (eraseRoleArg rt r t)
eraseSubstRoleArg _ _ _ _ RPhant _ = Refl
eraseSubstRoleArg rt c k0 e0 RRep t = eraseSubstTy rt c k0 e0 t
eraseSubstRoleArg rt c k0 e0 RNom t = eraseSubstTy rt c k0 e0 t

-- | 'eraseSubstTy' on role-tagged arguments.
eraseSubstRoleArgs ::
    foreach (rt :: RoleTable) (c :: Nat) (k0 :: Co) (e0 :: Expr) (rs :: List Role) (ts :: List Ty) ->
    eraseRoleArgs rt rs (substTys c (cohRepl k0 e0) ts) :~: substUs c (eraseE rt e0) (eraseRoleArgs rt rs ts)
eraseSubstRoleArgs _ _ _ _ _ [] = Refl
eraseSubstRoleArgs rt c k0 e0 [] (t : ts) = case eraseSubstTy rt c k0 e0 t of
    Refl -> case eraseSubstTys rt c k0 e0 ts of
        Refl -> Refl
eraseSubstRoleArgs rt c k0 e0 (r : rs) (t : ts) = case eraseSubstRoleArg rt c k0 e0 r t of
    Refl -> case eraseSubstRoleArgs rt c k0 e0 rs ts of
        Refl -> Refl

-- | Erasure commutes with a coherent substitution.
eraseSubstTy ::
    foreach (rt :: RoleTable) (c :: Nat) (k0 :: Co) (e0 :: Expr) (t :: Ty) ->
    eraseTy rt (substTy c (cohRepl k0 e0) t) :~: substU c (eraseE rt e0) (eraseTy rt t)
eraseSubstTy rt c k0 e0 (TVar x) = eraseVarTy rt k0 e0 (thick c x)
eraseSubstTy rt c k0 e0 (TArr a b) = case eraseSubstTy rt c k0 e0 a of
    Refl -> case eraseSubstTy rt c k0 e0 b of
        Refl -> Refl
eraseSubstTy rt c k0 e0 (TAll _ b) = case shiftCohRepl Zero k0 e0 of
    Refl -> case eraseSubstTy rt (Succ c) (shiftCo Zero k0) (shiftE Zero e0) b of
        Refl -> case eraseShiftE rt Zero e0 of
            Refl -> Refl
eraseSubstTy rt c k0 e0 (TPi a b) = case shiftCohRepl Zero k0 e0 of
    Refl -> case eraseSubstTy rt c k0 e0 a of
        Refl -> case eraseSubstTy rt (Succ c) (shiftCo Zero k0) (shiftE Zero e0) b of
            Refl -> case eraseShiftE rt Zero e0 of
                Refl -> Refl
eraseSubstTy rt c k0 e0 (TCoArr t1 t2 b) = case shiftCohRepl Zero k0 e0 of
    Refl -> case eraseSubstTy rt c k0 e0 t1 of
        Refl -> case eraseSubstTy rt c k0 e0 t2 of
            Refl -> case eraseSubstTy rt (Succ c) (shiftCo Zero k0) (shiftE Zero e0) b of
                Refl -> case eraseShiftE rt Zero e0 of
                    Refl -> Refl
eraseSubstTy rt c k0 e0 (TCon d ts) = case eraseSubstRoleArgs rt c k0 e0 (rolesOf rt d) ts of
    Refl -> Refl
eraseSubstTy rt c k0 e0 (TPro _ _ ts) = case eraseSubstTys rt c k0 e0 ts of
    Refl -> Refl
eraseSubstTy rt c k0 e0 (TTm e) = eraseSubstE rt c k0 e0 e

-- | The variable case of 'eraseSubstTy'.
eraseVarTy ::
    foreach (rt :: RoleTable) (k0 :: Co) (e0 :: Expr) (m :: Maybe Nat) ->
    eraseTy rt (substVar (cohRepl k0 e0) m) :~: substVarU (eraseE rt e0) m
eraseVarTy rt _ e0 Nothing = eraseReflect rt e0
eraseVarTy _ _ _ (Just _) = Refl

-- | 'eraseSubstTy' on each type of a list.
eraseSubstTys ::
    foreach (rt :: RoleTable) (c :: Nat) (k0 :: Co) (e0 :: Expr) (ts :: List Ty) ->
    eraseTys rt (substTys c (cohRepl k0 e0) ts) :~: substUs c (eraseE rt e0) (eraseTys rt ts)
eraseSubstTys _ _ _ _ [] = Refl
eraseSubstTys rt c k0 e0 (t : ts) = case eraseSubstTy rt c k0 e0 t of
    Refl -> case eraseSubstTys rt c k0 e0 ts of
        Refl -> Refl

-- | 'eraseSubstTy' for an expression.
eraseSubstE ::
    foreach (rt :: RoleTable) (c :: Nat) (k0 :: Co) (e0 :: Expr) (e :: Expr) ->
    eraseE rt (substE c (cohRepl k0 e0) e) :~: substU c (eraseE rt e0) (eraseE rt e)
eraseSubstE rt c k0 e0 (EVar x) = eraseVarE rt k0 e0 (thick c x)
eraseSubstE rt c k0 e0 (ELam _ b) = case underE rt c k0 e0 b of
    Refl -> Refl
eraseSubstE rt c k0 e0 (ELamR _ b) = case underE rt c k0 e0 b of
    Refl -> Refl
eraseSubstE rt c k0 e0 (EApp f a) = case eraseSubstE rt c k0 e0 f of
    Refl -> case eraseSubstE rt c k0 e0 a of
        Refl -> Refl
eraseSubstE rt c k0 e0 (ETLam _ b) = case underE rt c k0 e0 b of
    Refl -> Refl
eraseSubstE rt c k0 e0 (ETApp e t) = case eraseSubstE rt c k0 e0 e of
    Refl -> case eraseSubstTy rt c k0 e0 t of
        Refl -> Refl
eraseSubstE rt c k0 e0 (ECoLam _ _ b) = case underE rt c k0 e0 b of
    Refl -> Refl
eraseSubstE rt c k0 e0 (ECoApp f _) = case eraseSubstE rt c k0 e0 f of
    Refl -> Refl
eraseSubstE rt c k0 e0 (ECast e _) = eraseSubstE rt c k0 e0 e
eraseSubstE rt c k0 e0 (ECastR e _) = eraseSubstE rt c k0 e0 e
eraseSubstE rt c k0 e0 (ECon _ _ _ ord xs kos es) = case substConArgsUOrd rt c k0 e0 ord xs kos es of
    Refl -> Refl
eraseSubstE rt c k0 e0 (ECase e _ alts) = case eraseSubstE rt c k0 e0 e of
    Refl -> case eraseSubstEs rt c k0 e0 alts of
        Refl -> Refl
eraseSubstE rt c k0 e0 (ECaseR _ e _ _ alts) = case eraseSubstE rt c k0 e0 e of
    Refl -> case eraseSubstEs rt c k0 e0 alts of
        Refl -> Refl
eraseSubstE rt c k0 e0 (ELet _ a b) = case eraseSubstE rt c k0 e0 a of
    Refl -> case underE rt c k0 e0 b of
        Refl -> Refl
eraseSubstE rt c k0 e0 (EFix _ e) = case underE rt c k0 e0 e of
    Refl -> Refl
eraseSubstE rt c k0 e0 (ETy t) = eraseSubstTy rt c k0 e0 t
eraseSubstE _ _ _ _ (EAbsurd _ _) = Refl

-- | 'eraseSubstE' under one binder.
underE ::
    foreach (rt :: RoleTable) (c :: Nat) (k0 :: Co) (e0 :: Expr) (b :: Expr) ->
    eraseE rt (substE (Succ c) (shiftRepl Zero (cohRepl k0 e0)) b) :~: substU (Succ c) (shiftU Zero (eraseE rt e0)) (eraseE rt b)
underE rt c k0 e0 b = case shiftCohRepl Zero k0 e0 of
    Refl -> case eraseSubstE rt (Succ c) (shiftCo Zero k0) (shiftE Zero e0) b of
        Refl -> case eraseShiftE rt Zero e0 of
            Refl -> Refl

-- | The variable case of 'eraseSubstE'.
eraseVarE ::
    foreach (rt :: RoleTable) (k0 :: Co) (e0 :: Expr) (m :: Maybe Nat) ->
    eraseE rt (substEVar (cohRepl k0 e0) m) :~: substVarU (eraseE rt e0) m
eraseVarE _ _ _ Nothing = Refl
eraseVarE _ _ _ (Just _) = Refl

-- | 'eraseSubstE' on each expression of a list.
eraseSubstEs ::
    foreach (rt :: RoleTable) (c :: Nat) (k0 :: Co) (e0 :: Expr) (es :: List Expr) ->
    eraseEs rt (substEs c (cohRepl k0 e0) es) :~: substUs c (eraseE rt e0) (eraseEs rt es)
eraseSubstEs _ _ _ _ [] = Refl
eraseSubstEs rt c k0 e0 (e : es) = case eraseSubstE rt c k0 e0 e of
    Refl -> case eraseSubstEs rt c k0 e0 es of
        Refl -> Refl

-- | A substitution moves into the erasures of the arguments of a constructor.
substConArgsUOrd ::
    foreach (rt :: RoleTable) (c :: Nat) (k0 :: Co) (e0 :: Expr) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    conArgsUOrd rt ord (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es)
        :~: substUs c (eraseE rt e0) (conArgsUOrd rt ord xs kos es)
substConArgsUOrd _ _ _ _ [] _ _ _ = Refl
substConArgsUOrd rt c k0 e0 (TagTy : ord) (x : xs) kos es = case eraseSubstTy rt c k0 e0 x of
    Refl -> case substConArgsUOrd rt c k0 e0 ord xs kos es of
        Refl -> Refl
substConArgsUOrd _ _ _ _ (TagTy : _) [] _ _ = Refl
substConArgsUOrd rt c k0 e0 (TagCo : ord) xs (_ : kos) es = case substConArgsUOrd rt c k0 e0 ord xs kos es of
    Refl -> Refl
substConArgsUOrd _ _ _ _ (TagCo : _) _ [] _ = Refl
substConArgsUOrd rt c k0 e0 (TagTm : ord) xs kos (e : es) = case eraseSubstE rt c k0 e0 e of
    Refl -> case substConArgsUOrd rt c k0 e0 ord xs kos es of
        Refl -> Refl
substConArgsUOrd _ _ _ _ (TagTm : _) _ _ [] = Refl

-- | Same-length witness between a type argument list and a role list.
type TyRoleLen :: List Ty -> List Role -> Type
data TyRoleLen ts rs where
    TRLNil :: TyRoleLen [] []
    TRLCons :: TyRoleLen ts rs -> TyRoleLen (t : ts) (r : rs)

-- | 'KArgs' and 'RoleLen' give 'TyRoleLen'.
kargsRoleLen :: KArgs sig g ts ks -> RoleLen ks rs -> TyRoleLen ts rs
kargsRoleLen KArgsNil RLNil = TRLNil
kargsRoleLen (KArgsCons _ kargs) (RLCons rl) = TRLCons (kargsRoleLen kargs rl)

-- | Shifting a type list preserves 'TyRoleLen'.
trlShift :: foreach (c :: Nat) (ts :: List Ty) -> TyRoleLen ts rs -> TyRoleLen (shiftTys c ts) rs
trlShift _ [] TRLNil = TRLNil
trlShift c (_ : ts) (TRLCons trl) = TRLCons (trlShift c ts trl)

-- | 'composeRole' of two non-phantom roles is non-phantom.
composeNotPhant :: NotPhant req -> NotPhant r -> NotPhant (composeRole req r)
composeNotPhant NPRep NPRep = NPRep
composeNotPhant NPRep NPNom = NPNom
composeNotPhant NPNom _ = NPNom

-- | Erasure of 'nthTy' matches 'nthU' on 'eraseRoleArgs' at any non-phantom position.
nthEraseRole ::
    foreach (rt :: RoleTable) (rs :: List Role) (ts :: List Ty) (p :: Nat) ->
    Lookup rs p r ->
    NotPhant r ->
    TyRoleLen ts rs ->
    eraseTy rt (nthTy ts p) :~: nthU (eraseRoleArgs rt rs ts) p
nthEraseRole _ [] [] _ l _ TRLNil = case l of {}
nthEraseRole _ (RRep : _) (_ : _) Zero Here _ (TRLCons _) = Refl
nthEraseRole _ (RNom : _) (_ : _) Zero Here _ (TRLCons _) = Refl
nthEraseRole _ (RPhant : _) (_ : _) Zero Here np (TRLCons _) = case np of {}
nthEraseRole rt (_ : rs) (_ : ts) (Succ p) (There l) np (TRLCons trl) = nthEraseRole rt rs ts p l np trl

{- | Erasure commutes with 'substParams' for any role-sound type at a
non-phantom demand. This justifies the 'PNew' step in completeness of
'RCNew'.
-}
eraseSubstParams ::
    forall req.
    foreach (rt :: RoleTable) (rs :: List Role) (ts :: List Ty) (t :: Ty) ->
    TyRoleLen ts rs ->
    NotPhant req ->
    RoleTy rt rs t req ->
    eraseTy rt (substParams ts t) :~: substParamsU (eraseRoleArgs rt rs ts) (eraseTy rt t)
eraseSubstParams rt rs ts (TVar p) trl np rty = case np of
    NPRep -> case rty of
        RTVar l ge -> nthEraseRole rt rs ts p l (notPhantGe NPRep ge) trl
    NPNom -> case rty of
        RTVar l ge -> nthEraseRole rt rs ts p l (notPhantGe NPNom ge) trl
eraseSubstParams rt rs ts (TArr a b) trl np rty = case np of
    NPRep -> case rty of
        RTArr ra rb -> case eraseSubstParams rt rs ts a trl NPRep ra of
            Refl -> case eraseSubstParams rt rs ts b trl NPRep rb of
                Refl -> Refl
    NPNom -> case rty of
        RTArr ra rb -> case eraseSubstParams rt rs ts a trl NPNom ra of
            Refl -> case eraseSubstParams rt rs ts b trl NPNom rb of
                Refl -> Refl
eraseSubstParams rt rs ts (TAll _ b) trl np rty = case np of
    NPRep -> case rty of
        RTAll rb -> case eraseSubstParams rt (RNom : rs) (TVar Zero : shiftTys Zero ts) b (TRLCons (trlShift Zero ts trl)) NPRep rb of
            Refl -> case eraseShiftRoleArgs rt Zero rs ts of
                Refl -> Refl
    NPNom -> case rty of
        RTAll rb -> case eraseSubstParams rt (RNom : rs) (TVar Zero : shiftTys Zero ts) b (TRLCons (trlShift Zero ts trl)) NPNom rb of
            Refl -> case eraseShiftRoleArgs rt Zero rs ts of
                Refl -> Refl
eraseSubstParams rt rs ts (TPi a b) trl np rty = case np of
    NPRep -> case rty of
        RTPi ra rb -> case eraseSubstParams rt rs ts a trl NPNom ra of
            Refl -> case eraseSubstParams rt (RNom : rs) (TVar Zero : shiftTys Zero ts) b (TRLCons (trlShift Zero ts trl)) NPRep rb of
                Refl -> case eraseShiftRoleArgs rt Zero rs ts of
                    Refl -> Refl
    NPNom -> case rty of
        RTPi ra rb -> case eraseSubstParams rt rs ts a trl NPNom ra of
            Refl -> case eraseSubstParams rt (RNom : rs) (TVar Zero : shiftTys Zero ts) b (TRLCons (trlShift Zero ts trl)) NPNom rb of
                Refl -> case eraseShiftRoleArgs rt Zero rs ts of
                    Refl -> Refl
eraseSubstParams rt rs ts (TCoArr t1 t2 b) trl np rty = case np of
    NPRep -> case rty of
        RTCoArr r1 r2 rb -> case eraseSubstParams rt rs ts t1 trl NPNom r1 of
            Refl -> case eraseSubstParams rt rs ts t2 trl NPNom r2 of
                Refl -> case eraseSubstParams rt (RNom : rs) (TVar Zero : shiftTys Zero ts) b (TRLCons (trlShift Zero ts trl)) NPRep rb of
                    Refl -> case eraseShiftRoleArgs rt Zero rs ts of
                        Refl -> Refl
    NPNom -> case rty of
        RTCoArr r1 r2 rb -> case eraseSubstParams rt rs ts t1 trl NPNom r1 of
            Refl -> case eraseSubstParams rt rs ts t2 trl NPNom r2 of
                Refl -> case eraseSubstParams rt (RNom : rs) (TVar Zero : shiftTys Zero ts) b (TRLCons (trlShift Zero ts trl)) NPNom rb of
                    Refl -> case eraseShiftRoleArgs rt Zero rs ts of
                        Refl -> Refl
eraseSubstParams rt rs ts (TCon d us) trl np rty = case np of
    NPRep -> case rty of
        RTCon l rargs -> case rolesOfLookup rt l of
            Refl -> case eraseSubstParamsArgs rt rs ts us (rolesOf rt d) trl NPRep rargs of
                Refl -> Refl
    NPNom -> case rty of
        RTCon l rargs -> case rolesOfLookup rt l of
            Refl -> case eraseSubstParamsArgs rt rs ts us (rolesOf rt d) trl NPNom rargs of
                Refl -> Refl
eraseSubstParams rt rs ts (TPro _ _ us) trl np rty = case np of
    NPRep -> case rty of
        RTPro rtys -> case eraseSubstParamsTys rt rs ts us trl NPNom rtys of
            Refl -> Refl
    NPNom -> case rty of
        RTPro rtys -> case eraseSubstParamsTys rt rs ts us trl NPNom rtys of
            Refl -> Refl
eraseSubstParams _ _ _ (TTm _) _ np rty = case np of
    NPRep -> case rty of {}
    NPNom -> case rty of {}

-- | 'eraseSubstParams' on role-tagged type constructor arguments.
eraseSubstParamsArgs ::
    forall req.
    foreach (rt :: RoleTable) (rs :: List Role) (ts :: List Ty) (us :: List Ty) (drs :: List Role) ->
    TyRoleLen ts rs ->
    NotPhant req ->
    RoleArgs rt rs us drs req ->
    eraseRoleArgs rt drs (substParamsList ts us) :~: substParamsUs (eraseRoleArgs rt rs ts) (eraseRoleArgs rt drs us)
eraseSubstParamsArgs _ _ _ [] [] _ _ RANil = Refl
eraseSubstParamsArgs rt rs ts (_ : us) (RPhant : drs) trl np (RACons _ rest) =
    case eraseSubstParamsArgs rt rs ts us drs trl np rest of
        Refl -> Refl
eraseSubstParamsArgs rt rs ts (u : us) (RRep : drs) trl np (RACons ru rest) =
    case eraseSubstParams rt rs ts u trl (composeNotPhant np NPRep) ru of
        Refl -> case eraseSubstParamsArgs rt rs ts us drs trl np rest of
            Refl -> Refl
eraseSubstParamsArgs rt rs ts (u : us) (RNom : drs) trl np (RACons ru rest) =
    case eraseSubstParams rt rs ts u trl (composeNotPhant np NPNom) ru of
        Refl -> case eraseSubstParamsArgs rt rs ts us drs trl np rest of
            Refl -> Refl

-- | 'eraseSubstParams' on a list of types at one non-phantom demand.
eraseSubstParamsTys ::
    forall req.
    foreach (rt :: RoleTable) (rs :: List Role) (ts :: List Ty) (us :: List Ty) ->
    TyRoleLen ts rs ->
    NotPhant req ->
    RoleTys rt rs us req ->
    eraseTys rt (substParamsList ts us) :~: substParamsUs (eraseRoleArgs rt rs ts) (eraseTys rt us)
eraseSubstParamsTys _ _ _ [] _ _ RTysNil = Refl
eraseSubstParamsTys rt rs ts (u : us) trl np (RTysCons ru rest) =
    case eraseSubstParams rt rs ts u trl np ru of
        Refl -> case eraseSubstParamsTys rt rs ts us trl np rest of
            Refl -> Refl

-- | The erasure of an application to expressions.
eraseApplyArgs :: foreach (rt :: RoleTable) (f :: Expr) (es :: List Expr) -> eraseE rt (applyArgs f es) :~: applyU (eraseE rt f) (eraseEs rt es)
eraseApplyArgs _ _ [] = Refl
eraseApplyArgs rt f (e : es) = eraseApplyArgs rt (EApp f e) es

-- | The erasure of an alternative at its position.
eraseLookup :: foreach (rt :: RoleTable) (alts :: List Expr) -> Lookup alts i alt -> nthU (eraseEs rt alts) i :~: eraseE rt alt
eraseLookup _ (_ : _) Here = Refl
eraseLookup rt (_ : alts) (There l) = eraseLookup rt alts l
eraseLookup _ [] l = case l of {}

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
    forall defs.
    foreach (rt :: RoleTable) (ord :: List SlotTag) (j :: Nat) (co :: Co) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) ->
    Pars defs (conArgsUOrd rt ord xs kos es) (conArgsUOrd rt ord xs (pushKosOrd ord j co xsAll k kos es kosAll esAll) (pushEsOrd ord j co xsAll k kos es kosAll esAll))
parsConArgsUOrdPush _ [] _ _ _ _ _ _ _ _ _ = PNil
parsConArgsUOrdPush rt (TagTy : ord) j co xsAll kosAll esAll (x : xs) k kos es = PCons (parRefl (eraseTy rt x)) (parsConArgsUOrdPush rt ord j co xsAll kosAll esAll xs k kos es)
parsConArgsUOrdPush _ (TagTy : _) _ _ _ _ _ [] _ _ _ = PNil
parsConArgsUOrdPush rt (TagCo : ord) j co xsAll kosAll esAll xs k (_ : kos) es = PCons (parRefl (UNode Zero Zero [])) (parsConArgsUOrdPush rt ord j co xsAll kosAll esAll xs (Succ (Succ k)) kos es)
parsConArgsUOrdPush _ (TagCo : ord) j co xsAll kosAll esAll xs k [] es = case pushKosOrdNil ord j co xsAll (Succ (Succ k)) es kosAll esAll of
    Refl -> PNil
parsConArgsUOrdPush rt (TagTm : ord) j co xsAll kosAll esAll xs k kos (e : es) = PCons (parRefl (eraseE rt e)) (parsConArgsUOrdPush rt ord j co xsAll kosAll esAll xs (Succ k) kos es)
parsConArgsUOrdPush _ (TagTm : ord) j co xsAll kosAll esAll xs k kos [] = case pushEsOrdNil ord j co xsAll (Succ k) kos kosAll esAll of
    Refl -> PNil

-- | The representationally pushed coercions at no coercions are no coercions.
pushKosOrdRNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    pushKosOrdR ord j rco xs k [] es kos0 es0 :~: []
pushKosOrdRNil [] _ _ _ _ _ _ _ = Refl
pushKosOrdRNil (TagTy : ord) j rco xs k es kos0 es0 = pushKosOrdRNil ord j rco xs k es kos0 es0
pushKosOrdRNil (TagCo : ord) j rco xs k es kos0 es0 = pushKosOrdRNil ord j rco xs (Succ (Succ k)) es kos0 es0
pushKosOrdRNil (TagTm : ord) j rco xs k (_ : es) kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) es kos0 es0
pushKosOrdRNil (TagTm : ord) j rco xs k [] kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) [] kos0 es0

-- | The representationally pushed fields at no fields are no fields.
pushEsOrdRNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List Co) (kos0 :: List Co) (es0 :: List Expr) ->
    pushEsOrdR ord j rco xs k kos [] kos0 es0 :~: []
pushEsOrdRNil [] _ _ _ _ _ _ _ = Refl
pushEsOrdRNil (TagTy : ord) j rco xs k kos kos0 es0 = pushEsOrdRNil ord j rco xs k kos kos0 es0
pushEsOrdRNil (TagCo : ord) j rco xs k (_ : kos) kos0 es0 = pushEsOrdRNil ord j rco xs (Succ (Succ k)) kos kos0 es0
pushEsOrdRNil (TagCo : ord) j rco xs k [] kos0 es0 = pushEsOrdRNil ord j rco xs (Succ (Succ k)) [] kos0 es0
pushEsOrdRNil (TagTm : ord) j rco xs k kos kos0 es0 = pushEsOrdRNil ord j rco xs (Succ k) kos kos0 es0

-- | The representationally pushed arguments of a constructor are parallel steps of its arguments.
parsConArgsUOrdPushR ::
    forall defs.
    foreach (rt :: RoleTable) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) ->
    Pars defs (conArgsUOrd rt ord xs kos es) (conArgsUOrd rt ord xs (pushKosOrdR ord j rco xsAll k kos es kosAll esAll) (pushEsOrdR ord j rco xsAll k kos es kosAll esAll))
parsConArgsUOrdPushR _ [] _ _ _ _ _ _ _ _ _ = PNil
parsConArgsUOrdPushR rt (TagTy : ord) j rco xsAll kosAll esAll (x : xs) k kos es = PCons (parRefl (eraseTy rt x)) (parsConArgsUOrdPushR rt ord j rco xsAll kosAll esAll xs k kos es)
parsConArgsUOrdPushR _ (TagTy : _) _ _ _ _ _ [] _ _ _ = PNil
parsConArgsUOrdPushR rt (TagCo : ord) j rco xsAll kosAll esAll xs k (_ : kos) es = PCons (parRefl (UNode Zero Zero [])) (parsConArgsUOrdPushR rt ord j rco xsAll kosAll esAll xs (Succ (Succ k)) kos es)
parsConArgsUOrdPushR _ (TagCo : ord) j rco xsAll kosAll esAll xs k [] es = case pushKosOrdRNil ord j rco xsAll (Succ (Succ k)) es kosAll esAll of
    Refl -> PNil
parsConArgsUOrdPushR rt (TagTm : ord) j rco xsAll kosAll esAll xs k kos (e : es) = PCons (parRefl (eraseE rt e)) (parsConArgsUOrdPushR rt ord j rco xsAll kosAll esAll xs (Succ k) kos es)
parsConArgsUOrdPushR _ (TagTm : ord) j rco xsAll kosAll esAll xs k kos [] = case pushEsOrdRNil ord j rco xsAll (Succ k) kos kosAll esAll of
    Refl -> PNil

-- | The erasure of the tagged application of an alternative.
eraseApplyOrd ::
    foreach (rt :: RoleTable) (ord :: List SlotTag) (f :: Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    eraseE rt (applyOrd ord f xs kos es) :~: applyU (eraseE rt f) (conArgsUOrd rt ord xs kos es)
eraseApplyOrd _ [] _ _ _ _ = Refl
eraseApplyOrd rt (TagTy : ord) f (x : xs) kos es = eraseApplyOrd rt ord (ETApp f x) xs kos es
eraseApplyOrd _ (TagTy : _) _ [] _ _ = Refl
eraseApplyOrd rt (TagCo : ord) f xs (k : kos) es = eraseApplyOrd rt ord (ECoApp f k) xs kos es
eraseApplyOrd _ (TagCo : _) _ _ [] _ = Refl
eraseApplyOrd rt (TagTm : ord) f xs kos (e : es) = eraseApplyOrd rt ord (EApp f e) xs kos es
eraseApplyOrd _ (TagTm : _) _ _ _ [] = Refl

{- | A step is one parallel step of the erasure. See Note [Erased terms] and
Note [Retained subterms in the step lemmas] in "DHCore.Dep.StepLemmas".
-}
stepPar :: forall defs e'. foreach (rt :: RoleTable) (sig :: Sig) (e :: Expr) -> Step sig e e' -> Par defs (eraseE rt e) (eraseE rt e')
stepPar rt sig (EApp f a) st = case st of
    SAppL st' -> PApp (stepPar rt sig f st') (parRefl (eraseE rt a))
    SBeta -> betaPar rt f a ABeta
    SBetaR -> betaPar rt f a ABetaR
    SPushRApp -> parRefl (eraseE rt (EApp f a))
    SPushRAppR -> parRefl (eraseE rt (EApp f a))
stepPar rt sig (ETApp e t) st = case st of
    STAppL st' -> PApp (stepPar rt sig e st') (parRefl (eraseTy rt t))
    STBeta -> tbetaPar rt e t ATBeta
    SPushRTApp -> parRefl (eraseE rt (ETApp e t))
stepPar rt sig (ECoApp f co) st = case st of
    SCoAppL st' -> PApp (stepPar rt sig f st') (PNode PNil)
    SCoBeta -> cobetaPar rt f co ACoBeta
    SPushRCoApp -> parRefl (eraseE rt (ECoApp f co))
stepPar rt sig (ECast e co) st = case st of
    SCastCong st' -> stepPar rt sig e st'
    SCastLam _ -> parRefl (eraseE rt e)
    SCastNomR _ -> parRefl (eraseE rt e)
    SPush eq -> pushPar rt sig e co (APush eq)
stepPar rt sig (ECastR e rco) st = case st of
    SCastRCong st' -> stepPar rt sig e st'
    SCastRTrans _ -> parRefl (eraseE rt e)
    SPushRCon eq -> pushRPar rt sig e rco (ARPush eq)
stepPar rt sig (ECase e _ alts) st = case st of
    SCaseScrut st' -> PCase (stepPar rt sig e st') (parRefls (eraseEs rt alts))
    SCase l -> casePar rt e alts (ACase l)
stepPar rt sig (ECaseR _ e co _ alts) st = case st of
    SCaseRScrut st' -> PCaseR (stepPar rt sig e st') (parRefls (eraseEs rt alts))
    SCaseR l -> caseRPar rt e co alts (ACaseR l)
stepPar rt _ (ELet _ a b) SLet = case eraseSubstE rt Zero (CoRefl (TCon Zero [])) a b of
    Refl -> PBeta (parRefl (eraseE rt b)) (parRefl (eraseE rt a))
stepPar rt _ (EFix t e) SFix = case eraseSubstE rt Zero (CoRefl (TCon Zero [])) (EFix t e) e of
    Refl -> PUnroll (parRefl (eraseE rt e))
stepPar _ _ (EVar _) st = case st of {}
stepPar _ _ (ELam _ _) st = case st of {}
stepPar _ _ (ELamR _ _) st = case st of {}
stepPar _ _ (ETLam _ _) st = case st of {}
stepPar _ _ (ECoLam _ _ _) st = case st of {}
stepPar _ _ (ECon _ _ _ _ _ _ _) st = case st of {}
stepPar _ _ (ETy _) st = case st of {}
stepPar _ _ (EAbsurd _ _) st = case st of {}

-- | The beta steps of 'stepPar'.
betaPar :: forall defs e'. foreach (rt :: RoleTable) (f :: Expr) (a :: Expr) -> AppBeta f a e' -> Par defs (eraseE rt (EApp f a)) (eraseE rt e')
betaPar rt (ELam _ b) a ABeta = case eraseSubstE rt Zero (CoRefl (TCon Zero [])) a b of
    Refl -> PBeta (parRefl (eraseE rt b)) (parRefl (eraseE rt a))
betaPar rt (ELamR _ b) a ABetaR = case eraseSubstE rt Zero (CoRefl (TCon Zero [])) a b of
    Refl -> PBeta (parRefl (eraseE rt b)) (parRefl (eraseE rt a))
betaPar _ (EVar _) _ ev = case ev of {}
betaPar _ (EApp _ _) _ ev = case ev of {}
betaPar _ (ETLam _ _) _ ev = case ev of {}
betaPar _ (ETApp _ _) _ ev = case ev of {}
betaPar _ (ECoLam _ _ _) _ ev = case ev of {}
betaPar _ (ECoApp _ _) _ ev = case ev of {}
betaPar _ (ECast _ _) _ ev = case ev of {}
betaPar _ (ECastR _ _) _ ev = case ev of {}
betaPar _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
betaPar _ (ECase _ _ _) _ ev = case ev of {}
betaPar _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
betaPar _ (ELet _ _ _) _ ev = case ev of {}
betaPar _ (EFix _ _) _ ev = case ev of {}
betaPar _ (ETy _) _ ev = case ev of {}
betaPar _ (EAbsurd _ _) _ ev = case ev of {}

-- | The beta step of 'stepPar' for a type application.
tbetaPar :: forall defs e'. foreach (rt :: RoleTable) (f :: Expr) (t :: Ty) -> TAppBeta f t e' -> Par defs (eraseE rt (ETApp f t)) (eraseE rt e')
tbetaPar rt (ETLam _ b) t ATBeta = case eraseSubstE rt Zero (CoRefl (TCon Zero [])) (unreflect t) b of
    Refl -> case eraseUnreflect rt t of
        Refl -> PBeta (parRefl (eraseE rt b)) (parRefl (eraseTy rt t))
tbetaPar _ (EVar _) _ ev = case ev of {}
tbetaPar _ (ELam _ _) _ ev = case ev of {}
tbetaPar _ (ELamR _ _) _ ev = case ev of {}
tbetaPar _ (EApp _ _) _ ev = case ev of {}
tbetaPar _ (ETApp _ _) _ ev = case ev of {}
tbetaPar _ (ECoLam _ _ _) _ ev = case ev of {}
tbetaPar _ (ECoApp _ _) _ ev = case ev of {}
tbetaPar _ (ECast _ _) _ ev = case ev of {}
tbetaPar _ (ECastR _ _) _ ev = case ev of {}
tbetaPar _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
tbetaPar _ (ECase _ _ _) _ ev = case ev of {}
tbetaPar _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
tbetaPar _ (ELet _ _ _) _ ev = case ev of {}
tbetaPar _ (EFix _ _) _ ev = case ev of {}
tbetaPar _ (ETy _) _ ev = case ev of {}
tbetaPar _ (EAbsurd _ _) _ ev = case ev of {}

-- | The beta step of 'stepPar' for a coercion application.
cobetaPar :: forall defs e'. foreach (rt :: RoleTable) (f :: Expr) (co :: Co) -> CoAppBeta f co e' -> Par defs (eraseE rt (ECoApp f co)) (eraseE rt e')
cobetaPar rt (ECoLam _ _ b) co ACoBeta = case eraseSubstE rt Zero co (ETy (TCon Zero [])) b of
    Refl -> PBeta (parRefl (eraseE rt b)) (PNode PNil)
cobetaPar _ (EVar _) _ ev = case ev of {}
cobetaPar _ (ELam _ _) _ ev = case ev of {}
cobetaPar _ (ELamR _ _) _ ev = case ev of {}
cobetaPar _ (EApp _ _) _ ev = case ev of {}
cobetaPar _ (ETLam _ _) _ ev = case ev of {}
cobetaPar _ (ETApp _ _) _ ev = case ev of {}
cobetaPar _ (ECoApp _ _) _ ev = case ev of {}
cobetaPar _ (ECast _ _) _ ev = case ev of {}
cobetaPar _ (ECastR _ _) _ ev = case ev of {}
cobetaPar _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
cobetaPar _ (ECase _ _ _) _ ev = case ev of {}
cobetaPar _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
cobetaPar _ (ELet _ _ _) _ ev = case ev of {}
cobetaPar _ (EFix _ _) _ ev = case ev of {}
cobetaPar _ (ETy _) _ ev = case ev of {}
cobetaPar _ (EAbsurd _ _) _ ev = case ev of {}

-- | The push step of 'stepPar': the erasure does not change.
pushPar :: forall defs e'. foreach (rt :: RoleTable) (sig :: Sig) (e :: Expr) (co :: Co) -> CastPush sig e co e' -> Par defs (eraseE rt (ECast e co)) (eraseE rt e')
pushPar rt _ (ECon _ j _ ord xs kos es) co (APush _) = PCon (parsConArgsUOrdPush rt ord j co xs kos es xs Zero kos es)
pushPar _ _ (EVar _) _ ev = case ev of {}
pushPar _ _ (ELam _ _) _ ev = case ev of {}
pushPar _ _ (ELamR _ _) _ ev = case ev of {}
pushPar _ _ (EApp _ _) _ ev = case ev of {}
pushPar _ _ (ETLam _ _) _ ev = case ev of {}
pushPar _ _ (ETApp _ _) _ ev = case ev of {}
pushPar _ _ (ECoLam _ _ _) _ ev = case ev of {}
pushPar _ _ (ECoApp _ _) _ ev = case ev of {}
pushPar _ _ (ECast _ _) _ ev = case ev of {}
pushPar _ _ (ECastR _ _) _ ev = case ev of {}
pushPar _ _ (ECase _ _ _) _ ev = case ev of {}
pushPar _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
pushPar _ _ (ELet _ _ _) _ ev = case ev of {}
pushPar _ _ (EFix _ _) _ ev = case ev of {}
pushPar _ _ (ETy _) _ ev = case ev of {}
pushPar _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The representational push step of 'stepPar': the erasure does not change.
pushRPar :: forall defs e'. foreach (rt :: RoleTable) (sig :: Sig) (e :: Expr) (rco :: RCo) -> CastRPush sig e rco e' -> Par defs (eraseE rt (ECastR e rco)) (eraseE rt e')
pushRPar rt _ (ECon _ j _ ord xs kos es) rco (ARPush _) = PCon (parsConArgsUOrdPushR rt ord j rco xs kos es xs Zero kos es)
pushRPar _ _ (EVar _) _ ev = case ev of {}
pushRPar _ _ (ELam _ _) _ ev = case ev of {}
pushRPar _ _ (ELamR _ _) _ ev = case ev of {}
pushRPar _ _ (EApp _ _) _ ev = case ev of {}
pushRPar _ _ (ETLam _ _) _ ev = case ev of {}
pushRPar _ _ (ETApp _ _) _ ev = case ev of {}
pushRPar _ _ (ECoLam _ _ _) _ ev = case ev of {}
pushRPar _ _ (ECoApp _ _) _ ev = case ev of {}
pushRPar _ _ (ECast _ _) _ ev = case ev of {}
pushRPar _ _ (ECastR _ _) _ ev = case ev of {}
pushRPar _ _ (ECase _ _ _) _ ev = case ev of {}
pushRPar _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
pushRPar _ _ (ELet _ _ _) _ ev = case ev of {}
pushRPar _ _ (EFix _ _) _ ev = case ev of {}
pushRPar _ _ (ETy _) _ ev = case ev of {}
pushRPar _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The match step of 'stepPar' for an ordinary match.
casePar :: forall defs e'. foreach (rt :: RoleTable) (e :: Expr) (alts :: List Expr) -> CaseHit e alts e' -> Par defs (UCase (eraseE rt e) (eraseEs rt alts)) (eraseE rt e')
casePar rt (ECon _ _ _ ord xs kos es) alts (ACase l) = case lookupVal alts l of
    Got alt Refl -> case eraseApplyOrd rt ord alt xs kos es of
        Refl -> case eraseLookup rt alts l of
            Refl -> PMatch (parRefls (conArgsUOrd rt ord xs kos es)) (parRefls (eraseEs rt alts))
casePar _ (EVar _) _ ev = case ev of {}
casePar _ (ELam _ _) _ ev = case ev of {}
casePar _ (ELamR _ _) _ ev = case ev of {}
casePar _ (EApp _ _) _ ev = case ev of {}
casePar _ (ETLam _ _) _ ev = case ev of {}
casePar _ (ETApp _ _) _ ev = case ev of {}
casePar _ (ECoLam _ _ _) _ ev = case ev of {}
casePar _ (ECoApp _ _) _ ev = case ev of {}
casePar _ (ECast _ _) _ ev = case ev of {}
casePar _ (ECastR _ _) _ ev = case ev of {}
casePar _ (ECase _ _ _) _ ev = case ev of {}
casePar _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
casePar _ (ELet _ _ _) _ ev = case ev of {}
casePar _ (EFix _ _) _ ev = case ev of {}
casePar _ (ETy _) _ ev = case ev of {}
casePar _ (EAbsurd _ _) _ ev = case ev of {}

-- | The match step of 'stepPar' for a retained match.
caseRPar ::
    forall defs e'.
    foreach (rt :: RoleTable) (e :: Expr) (co :: Co) (alts :: List Expr) ->
    CaseRHit e co alts e' ->
    Par defs (UCaseR (eraseE rt e) (eraseEs rt alts)) (eraseE rt e')
caseRPar rt (ECon _ _ [] ord [] [] es) _ alts (ACaseR l) = case lookupVal alts l of
    Got alt Refl -> case eraseApplyOrd rt ord alt [] [] es of
        Refl -> case eraseLookup rt alts l of
            Refl -> PMatchR (parRefls (conArgsUOrd rt ord [] [] es)) (parRefls (eraseEs rt alts))
caseRPar _ (ECon _ _ (_ : _) _ _ _ _) _ _ ev = case ev of {}
caseRPar _ (ECon _ _ [] _ (_ : _) _ _) _ _ ev = case ev of {}
caseRPar _ (ECon _ _ [] _ [] (_ : _) _) _ _ ev = case ev of {}
caseRPar _ (EVar _) _ _ ev = case ev of {}
caseRPar _ (ELam _ _) _ _ ev = case ev of {}
caseRPar _ (ELamR _ _) _ _ ev = case ev of {}
caseRPar _ (EApp _ _) _ _ ev = case ev of {}
caseRPar _ (ETLam _ _) _ _ ev = case ev of {}
caseRPar _ (ETApp _ _) _ _ ev = case ev of {}
caseRPar _ (ECoLam _ _ _) _ _ ev = case ev of {}
caseRPar _ (ECoApp _ _) _ _ ev = case ev of {}
caseRPar _ (ECast _ _) _ _ ev = case ev of {}
caseRPar _ (ECastR _ _) _ _ ev = case ev of {}
caseRPar _ (ECase _ _ _) _ _ ev = case ev of {}
caseRPar _ (ECaseR _ _ _ _ _) _ _ ev = case ev of {}
caseRPar _ (ELet _ _ _) _ _ ev = case ev of {}
caseRPar _ (EFix _ _) _ _ ev = case ev of {}
caseRPar _ (ETy _) _ _ ev = case ev of {}
caseRPar _ (EAbsurd _ _) _ _ ev = case ev of {}
