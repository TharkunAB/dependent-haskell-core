{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Coercion erasure for the consistency proof of the second kernel. See Note
[Erased terms].
-}
module DHCore.Dep.Erase (
    eraseKind (..),
    funNode (..),
    funNodeFields (..),
    funFields (..),
    retClass (..),
    primTypeTag (..),
    repTag (..),
    eraseTy (..),
    eraseTys (..),
    eraseE (..),
    eraseEs (..),
    eraseSubstParamsKind (..),
    eraseSubstParams (..),
    eraseSubstParamsKindD (..),
    eraseSubstParamsD (..),
    eraseArgs (..),
    eraseTyArgs (..),
    eraseReflect (..),
    eraseUnreflect (..),
    eraseUnreflects (..),
    eraseApplyTyArgs (..),
    eraseTConApp (..),
    eraseApplyArgs (..),
    eraseApplyOrd (..),
    eraseBranchAt (..),
    eraseLookup (..),
    lookupErase (..),
    callErase (..),
    conArgsUOrd (..),
    eraseShiftKind (..),
    eraseShiftTy (..),
    eraseShiftTys (..),
    eraseShiftE (..),
    paramsWeakenU (..),
    paramsWeakenUs (..),
    paramsWeakenInnerArms (..),
    eraseOuterDemand (..),
    eraseDemandArms (..),
    erasedPackWitness (..),
    paramsOpenU (..),
    eraseOpenPackBody (..),
    eraseOpenArms (..),
    paramsObservedArms (..),
    eraseSubstKind (..),
    eraseSubstTy (..),
    eraseSubstE (..),
    eraseSubstTys (..),
    eraseInstTy (..),
    eraseInstKind (..),
    eraseInstKindCo (..),
    eraseCastKindVar (..),
    eraseAdjustAllBody (..),
    eraseAdjustFunKind (..),
    eraseInstTyE (..),
    eraseInstTmE (..),
    eraseInstCoE (..),
    eraseInstSizeOrdE (..),
    eraseInstSizeSubE (..),
    eraseAdjustLamBody (..),
    eraseAdjustTLamBody (..),
    eraseAdjustFixBody (..),
    eraseInstTm (..),
    eraseInstCo (..),
    eraseInstRCo (..),
    pushXsOrdRNil (..),
    pushKosOrdRNil (..),
    pushEsOrdRNil (..),
    revAppendUs (..),
    revUs (..),
    eraseRevAppendTys (..),
    eraseRevTys (..),
    substSelfShiftVar (..),
    substSelfShiftU (..),
    substSelfShiftUs (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Ends
import DHCore.Dep.PrimCase (branchAt (..))
import DHCore.Dep.Reflect (shiftCohEvidence)
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Untyped
import DHCore.Type (maybeSucc (..), shiftVar (..), thick (..))
import Data.List.Thinning.Dependent (Insert (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Erased coercion marker]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The marker in 'eraseTy', 'eraseE', and 'conArgsUOrd' is the closed value
of 'uBullet'. Keep the constructor form in these equations. A nullary
definition in a source-table equation prevents the compiler from
exporting the recursive erasure equations needed by the substitution
proofs.
-}

{- Note [Erased terms]
~~~~~~~~~~~~~~~~~~~~~~
The parallel rewrite relation of the thesis works on types without their
coercions (Definition C.47, coercion erasure). Here erasure also removes
type annotations, so one syntax 'U' holds the erasure of types and of
expressions:

  * a cast (expression cast or type cast) is its body, and a coercion is the
    constant 'uBullet' (the erasure of 'unitBody', disjoint from @UNode Zero@);
  * a lambda of any kind is 'ULam', a type application applies the erased
    type, and a coercion application applies 'uBullet';
  * a constructor drops its type arguments and keeps its existential types,
    a 'uBullet' for each equation, and its fields, in telescope order
    ('conArgsUOrd'); a promoted constructor is the same 'UCon';
  * a @let@ is a beta redex, a type constructor is @UNode Zero d []@ applied
    via curried 'UTyApp', and other type formers are 'UNode' with a tag
    (1 for ordinary and retained functions, 2 for @forall@ with 'eraseKind', 4 for
    coercion function, 5 for @EAbsurd@, and 6 for kinds: 0='KType', 1='KTy',
    2='KFun', 3='KCoFun', 4=unboxed 'IntRep', 5=unboxed 'WordRep'). Tag 7 is an
    existential. Its datum records visibility. Tag 9 denotes a primitive
    type. Its datum identifies the primitive type.
    A function records its visibility, nominal matchability, domain, and
    bound codomain. An ordinary arrow shifts its codomain under this binder.
    Required and ordinary functions use the visible class. Both invisible
    annotations use the hidden class. A universal type or function kind
    also records its matchability operand at nominal role. Tag 10 denotes the matchability type.
    Its two values use 'UCon Zero'. User constructors use 'UCon (Succ d)'.
    'ECaseMatch' erases to 'UCase' with the matchable branch first. Both
    branches stay in the outer context because the constructors have no fields.
    'UPack' stores an existential package's witness and payload. For a visible
    opening, substitute the witness under the payload binder. One beta step
    then substitutes the payload.
    A direct case on a package payload keeps the package in 'UOpen'.
    Its body binds the payload at zero and the witness at one. Shift the
    alternatives past the payload so only the scrutinee uses it.
    A strict literal case keeps its keys. Each explicit branch and the
    default branch bind the observed literal at index zero.
    Use 'UBind' for a bound body and 'UNom' around the two
    nominal sides of 'TCoArr' and the type inside 'KTy'.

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

-- | Distinguish the primitive type constructors in consistency erasure.
primTypeTag :: PrimTy -> Nat
primTypeTag PInt = Zero
primTypeTag PChar = Succ Zero
primTypeTag PWord = Succ (Succ Zero)
primTypeTag PFloat = Succ (Succ (Succ Zero))
primTypeTag PDouble = Succ (Succ (Succ (Succ Zero)))
primTypeTag PByteArray = Succ (Succ (Succ (Succ (Succ Zero))))
primTypeTag PUnit = Succ (Succ (Succ (Succ (Succ (Succ Zero)))))

-- | Distinguish the concrete unlifted representations.
repTag :: UnliftedRep -> Nat
repTag IntRep = Zero
repTag WordRep = Succ Zero
repTag FloatRep = Succ (Succ Zero)
repTag DoubleRep = Succ (Succ (Succ Zero))
repTag BoxedUnliftedRep = Succ (Succ (Succ (Succ Zero)))
repTag ZeroBitRep = Succ (Succ (Succ (Succ (Succ Zero))))
repTag LiftedSoloRep = Succ (Succ (Succ (Succ (Succ (Succ Zero)))))

-- | The erasure of a kind. 'KTy' wraps its type in 'UNom' so representational reduction stays nominal inside kinds.
eraseKind :: Kind -> U
eraseKind (KUnboxed rep) = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ (Succ (Succ (Succ (repTag rep))))) []
eraseKind KType = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
eraseKind (KTy a) = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) [UNom (eraseTy a)]
eraseKind (KFun m k1 k2) = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ (Succ Zero)) [UNom (eraseTy m), eraseKind k1, UBind (eraseKind k2)]
eraseKind (KCoFun t1 t2 k) = UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ (Succ (Succ Zero))) [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseKind k)]

{- Note [Erased function fields]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Write the four constructors directly in the recursive erasure. At -O2,
using funNode in these equations can withdraw the erasure table.
The elimination proofs use funFields. Its cons form avoids list fusion,
and funNodeFields checks the equations required in client modules.
-}

-- | Visible ordinary and retained arrows use the same nominal class.
retClass :: RetVis -> VisibilityClass
retClass Required = VisibleClass
retClass Specified = InvisibleClass
retClass Inferred = InvisibleClass
retClass Dictionary = DictionaryClass

-- | The body of either function form lives under one binder.
funFields :: VisibilityClass -> U -> U -> U -> U -> List U
funFields vis mf pi a b = UVisibility vis : UNom mf : UNom pi : a : UBind b : []

-- | Encode a function with a scoped result at a rigid head.
funNode :: TermMode -> VisibilityClass -> U -> U -> U -> U -> U
funNode tm vis mf pi a b = UNode (Succ Zero) (termModeTag tm) (funFields vis mf pi a b)

-- | The function node contains the same five fields for every visibility and mode.
funNodeFields ::
    foreach (tm :: TermMode) (vis :: VisibilityClass) (mf :: U) (pi :: U) (a :: U) (b :: U) ->
    funNode tm vis mf pi a b :~: UNode (Succ Zero) (termModeTag tm) (UVisibility vis : UNom mf : UNom pi : a : UBind b : [])
funNodeFields _ _ _ _ _ _ = Refl

-- | The erasure of a type. See Note [Erased terms].
eraseTy :: Ty -> U
eraseTy (TSolo a) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))) Zero [eraseTy a]
eraseTy TMatchability = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) Zero []
eraseTy TMultiplicity = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) Zero []
eraseTy TMultOne = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) Zero []
eraseTy TMultMany = UNode (Succ (Succ (Succ Zero))) Zero []
eraseTy (TMultMul p q) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) Zero [UNom (eraseTy p), UNom (eraseTy q)]
eraseTy TSize = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) Zero []
eraseTy TExtSize = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) Zero []
eraseTy TSize0 = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) Zero []
eraseTy (TSizeUp i) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) Zero [UNom (eraseTy i)]
eraseTy (TSizeMax i j) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) Zero [UNom (eraseTy i), UNom (eraseTy j)]
eraseTy (TSizeFin i) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) Zero [UNom (eraseTy i)]
eraseTy TSizeInfty = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))) Zero []
eraseTy (TSizeLt s i j) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))) (sizeSortTag s) [UNom (eraseTy i), UNom (eraseTy j)]
eraseTy (TSizeLe s i j) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))) (sizeSortTag s) [UNom (eraseTy i), UNom (eraseTy j)]
eraseTy (TSizeSub a b) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))) Zero [UNom (eraseTy a), UNom (eraseTy b)]
eraseTy (TDelayed s i f) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))) (sizeSortTag s) [UNom (eraseTy i), UNom (eraseTy f)]
eraseTy (TSizeArr p b) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))))))))) Zero [UNom (eraseTy p), eraseTy b]
eraseTy (TVar x) = UVar x
eraseTy (TArr tm m pi a b) = UNode (Succ Zero) (termModeTag tm) [UVisibility VisibleClass, UNom (eraseTy m), UNom (eraseTy pi), eraseTy a, UBind (shiftU Zero (eraseTy b))]
eraseTy (TAll tm m k b) = UNode (Succ (Succ Zero)) (termModeTag tm) [UNom (eraseTy m), eraseKind k, UBind (eraseTy b)]
eraseTy (TExists flag k b) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) (existsFlagTag flag) [eraseKind k, UBind (eraseTy b)]
eraseTy (TPi tm vis pi a b) = UNode (Succ Zero) (termModeTag tm) [UVisibility (retClass vis), UNom (UCon Zero (Succ Zero) []), UNom (eraseTy pi), eraseTy a, UBind (eraseTy b)]
eraseTy (TCoArr t1 t2 b) = UNode (Succ (Succ (Succ (Succ Zero)))) Zero [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b)]
eraseTy (TCoArrR t1 t2 b) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) Zero [eraseTy t1, eraseTy t2, UBind (eraseTy b)]
eraseTy (TPrim p) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (primTypeTag p) []
eraseTy (TFam f args) = UFam f (eraseTys args)
eraseTy (TCon d) = UNode Zero d []
eraseTy (TApp f a) = UTyApp (eraseTy f) (eraseTy a)
eraseTy (TCast t _) = eraseTy t
eraseTy (TCApp f _) =
    UTyApp
        (eraseTy f)
        ( UNode
            (Succ (Succ Zero))
            Zero
            [ UNom (UCon Zero (Succ Zero) [])
            , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
            , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UNom (UNode (Succ (Succ (Succ Zero))) Zero []), UVar Zero, UBind (UVar (Succ Zero))])
            ]
        )
eraseTy (TPro d i _ fs) = UCon (Succ d) i (eraseTys fs)
eraseTy (THidden pkg) = UOpen (eraseE pkg) (UVar (Succ Zero))
eraseTy (TTm e) = eraseE e

-- | 'eraseTy' on each type of a list.
eraseTys :: List Ty -> List U
eraseTys [] = []
eraseTys (t : ts) = eraseTy t : eraseTys ts

-- | Erase the type of each entry of a parameter environment.
eraseArgs :: List Arg -> List U
eraseArgs [] = []
eraseArgs (a : as) = eraseTy (argTy a) : eraseArgs as

-- | The erasure of an expression. See Note [Erased terms].
eraseE :: Expr -> U
eraseE (EMatch flag) = UCon Zero (matchFlagTag flag) []
eraseE EMultOne = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) Zero []
eraseE EMultMany = UNode (Succ (Succ (Succ Zero))) Zero []
eraseE (EMultMul p q) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) Zero [UNom (eraseE p), UNom (eraseE q)]
eraseE ESize0 = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) Zero []
eraseE (ESizeUp i) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) Zero [UNom (eraseE i)]
eraseE (ESizeMax i j) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) Zero [UNom (eraseE i), UNom (eraseE j)]
eraseE (ESizeFin i) = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) Zero [UNom (eraseE i)]
eraseE ESizeInfty = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))) Zero []
eraseE (EVar x) = UVar x
eraseE (ELam _ _ _ b) = ULam (eraseE b)
eraseE (ELamR _ _ _ _ b) = ULam (eraseE b)
eraseE (ESolo e) = ULam (UApp (UVar Zero) (shiftU Zero (eraseE e)))
eraseE (ECaseSolo e arm) = UApp (eraseE e) (eraseE arm)
eraseE (EIntAdd w f a) = UIntAdd w (eraseE f) (eraseE a)
eraseE (EApp f a) = UApp (eraseE f) (eraseE a)
eraseE (ETLam _ _ b) = ULam (eraseE b)
eraseE (ETApp e t) = UApp (eraseE e) (eraseTy t)
eraseE (ECoLam _ _ b) = ULam (eraseE b)
eraseE (ECoLamR _ _ b) = ULam (eraseE b)
eraseE (ECoApp f _) =
    UApp
        (eraseE f)
        ( UNode
            (Succ (Succ Zero))
            Zero
            [ UNom (UCon Zero (Succ Zero) [])
            , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
            , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UNom (UNode (Succ (Succ (Succ Zero))) Zero []), UVar Zero, UBind (UVar (Succ Zero))])
            ]
        )
eraseE (ECoAppR f _) =
    UApp
        (eraseE f)
        ( UNode
            (Succ (Succ Zero))
            Zero
            [ UNom (UCon Zero (Succ Zero) [])
            , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
            , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UNom (UNode (Succ (Succ (Succ Zero))) Zero []), UVar Zero, UBind (UVar (Succ Zero))])
            ]
        )
eraseE (ECast e _) = eraseE e
eraseE (ECastR e _) = eraseE e
eraseE (ESubMult e _) = eraseE e
eraseE (ELit l) = ULit l
eraseE (EPack _ w e) = UPack (eraseTy w) (eraseE e)
eraseE (EObservedField _ pkg _) = UOpen (eraseE pkg) (UVar Zero)
eraseE (EPrivateField _ _ pkg) = UOpen (eraseE pkg) (UVar Zero)
eraseE (EUnpack _ _ pkg _ body) = UApp (ULam (substU (Succ Zero) (shiftU Zero (UOpen (eraseE pkg) (UVar (Succ Zero)))) (eraseE body))) (UOpen (eraseE pkg) (UVar Zero))
eraseE (EObservedCase _ orig cur _ arms) =
    UCase
        (UOpen (eraseE cur) (UVar Zero))
        (substUs Zero (UOpen (eraseE orig) (UVar Zero)) (substUs (Succ Zero) (shiftU Zero (UOpen (eraseE cur) (UVar (Succ Zero)))) (eraseEs arms)))
eraseE (EUnpackNested _ p _ arms) = UOpen (eraseE p) (UOpen (UVar Zero) (UCase (UVar Zero) (shiftUs Zero (shiftUs (Succ Zero) (eraseEs arms)))))
eraseE (EUnpackCase _ pkg _ arms) = UOpen (eraseE pkg) (UCase (UVar Zero) (shiftUs Zero (eraseEs arms)))
eraseE (EUnpackPack _ _ w e body) =
    UApp (ULam (substU (Succ Zero) (shiftU Zero (eraseTy w)) (eraseE body))) (eraseE e)
eraseE (ECon d i _ ord xs kos es) = UCon (Succ d) i (conArgsUOrd ord xs kos es)
eraseE (ECaseMatch e _ m u) = UCase (eraseE e) [eraseE m, eraseE u]
eraseE (ECaseLit e _ keys alts def) = UCaseLit (eraseE e) keys (eraseEs alts) (eraseE def)
eraseE (ECase _ e _ alts) = UCase (eraseE e) (eraseEs alts)
eraseE (ECaseR _ _ e _ _ alts) = UCaseR (eraseE e) (eraseEs alts)
eraseE (ELet _ _ a b) = UApp (ULam (eraseE b)) (eraseE a)
eraseE (EFix _ e) = UFix (eraseE e)
eraseE (ETy t) = eraseTy t
eraseE (EAbsurd _ _) = UNode (Succ (Succ (Succ (Succ (Succ Zero))))) Zero []
eraseE (ESizeOrdLam _ b) = ULam (eraseE b)
eraseE (ESizeSubLam _ _ b) = ULam (eraseE b)
eraseE (ESizeOrdApp f _) =
    UApp
        (eraseE f)
        ( UNode
            (Succ (Succ Zero))
            Zero
            [ UNom (UCon Zero (Succ Zero) [])
            , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
            , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UNom (UNode (Succ (Succ (Succ Zero))) Zero []), UVar Zero, UBind (UVar (Succ Zero))])
            ]
        )
eraseE (ESizeSubApp f _) =
    UApp
        (eraseE f)
        ( UNode
            (Succ (Succ Zero))
            Zero
            [ UNom (UCon Zero (Succ Zero) [])
            , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
            , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UNom (UNode (Succ (Succ (Succ Zero))) Zero []), UVar Zero, UBind (UVar (Succ Zero))])
            ]
        )
eraseE (EDelay _ _ _ g) = eraseE g
eraseE (EForce j _ d) =
    UApp
        (UApp (eraseE d) (eraseTy j))
        ( UNode
            (Succ (Succ Zero))
            Zero
            [ UNom (UCon Zero (Succ Zero) [])
            , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
            , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UNom (UNode (Succ (Succ (Succ Zero))) Zero []), UVar Zero, UBind (UVar (Succ Zero))])
            ]
        )
eraseE (ECoerceSize e _) = eraseE e

-- | 'eraseE' on each expression of a list.
eraseEs :: List Expr -> List U
eraseEs [] = []
eraseEs (e : es) = eraseE e : eraseEs es

-- | The erasure of the type form of an expression is its erasure.
eraseReflect :: foreach (e :: Expr) -> eraseTy (reflect e) :~: eraseE e
eraseReflect (EMatch _) = Refl
eraseReflect EMultOne = Refl
eraseReflect EMultMany = Refl
eraseReflect (EMultMul p q) = case eraseReflect p of
    Refl -> case eraseReflect q of
        Refl -> Refl
eraseReflect ESize0 = Refl
eraseReflect (ESizeUp i) = case eraseReflect i of Refl -> Refl
eraseReflect (ESizeMax i j) = case eraseReflect i of
    Refl -> case eraseReflect j of Refl -> Refl
eraseReflect (ESizeFin i) = case eraseReflect i of Refl -> Refl
eraseReflect ESizeInfty = Refl
eraseReflect (EVar _) = Refl
eraseReflect (ECon d i ts ord xs kos es) = eraseReflectCon d i ts ord xs kos es
eraseReflect (ELam _ _ _ _) = Refl
eraseReflect (ELamR _ _ _ _ _) = Refl
eraseReflect (EIntAdd _ _ _) = Refl
eraseReflect (ESolo _) = Refl
eraseReflect (ECaseSolo _ _) = Refl
eraseReflect (EApp _ _) = Refl
eraseReflect (ETLam _ _ _) = Refl
eraseReflect (ETApp _ _) = Refl
eraseReflect (ECoLam _ _ _) = Refl
eraseReflect (ECoLamR _ _ _) = Refl
eraseReflect (ECoApp _ _) = Refl
eraseReflect (ECoAppR _ _) = Refl
eraseReflect (ECast _ _) = Refl
eraseReflect (ECastR _ _) = Refl
eraseReflect (ESubMult _ _) = Refl
eraseReflect (ELit _) = Refl
eraseReflect (EPack _ _ _) = Refl
eraseReflect (EObservedField _ _ _) = Refl
eraseReflect (EObservedCase _ _ _ _ _) = Refl
eraseReflect (EPrivateField _ _ _) = Refl
eraseReflect (EUnpack _ _ _ _ _) = Refl
eraseReflect (EUnpackNested _ _ _ _) = Refl
eraseReflect (EUnpackCase _ _ _ _) = Refl
eraseReflect (EUnpackPack _ _ _ _ _) = Refl
eraseReflect (ECaseMatch _ _ _ _) = Refl
eraseReflect (ECaseLit _ _ _ _ _) = Refl
eraseReflect (ECase _ _ _ _) = Refl
eraseReflect (ECaseR _ _ _ _ _ _) = Refl
eraseReflect (ELet _ _ _ _) = Refl
eraseReflect (EFix _ _) = Refl
eraseReflect (ETy _) = Refl
eraseReflect (EAbsurd _ _) = Refl
eraseReflect (ESizeOrdLam _ _) = Refl
eraseReflect (ESizeSubLam _ _ _) = Refl
eraseReflect (ESizeOrdApp _ _) = Refl
eraseReflect (ESizeSubApp _ _) = Refl
eraseReflect (EDelay _ _ _ _) = Refl
eraseReflect (EForce _ _ _) = Refl
eraseReflect (ECoerceSize _ _) = Refl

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
allTagTmConArgs (TagTyK : _) _ eq = case eq of {}
allTagTmConArgs (TagTyArr : _) _ eq = case eq of {}
allTagTmConArgs (TagCo : _) _ eq = case eq of {}
allTagTmConArgs (TagPrim : _) _ eq = case eq of {}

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
    foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    eraseTy (reflectCon d i ts ord xs kos es) :~: eraseE (ECon d i ts ord xs kos es)
eraseReflectCon d i ts ord [] [] es = eraseReflectConFlag (allTagTmLen ord es) d i ts ord es Refl
eraseReflectCon _ _ _ _ (_ : _) _ _ = Refl
eraseReflectCon _ _ _ _ [] (_ : _) _ = Refl

-- | The erasures of the arguments of a constructor, in telescope order.
conArgsUOrd :: List SlotTag -> List Ty -> List RArg -> List Expr -> List U
conArgsUOrd [] _ _ _ = []
conArgsUOrd (TagTy : ord) (x : xs) kos es = eraseTy x : conArgsUOrd ord xs kos es
conArgsUOrd (TagTy : _) [] _ _ = []
conArgsUOrd (TagTyK : ord) (x : xs) kos es = eraseTy x : conArgsUOrd ord xs kos es
conArgsUOrd (TagTyK : _) [] _ _ = []
conArgsUOrd (TagTyArr : ord) (x : xs) kos es = eraseTy x : conArgsUOrd ord xs kos es
conArgsUOrd (TagTyArr : _) [] _ _ = []
conArgsUOrd (TagCo : ord) xs (_ : kos) es =
    ( UNode
        (Succ (Succ Zero))
        Zero
        [ UNom (UCon Zero (Succ Zero) [])
        , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
        , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UNom (UNode (Succ (Succ (Succ Zero))) Zero []), UVar Zero, UBind (UVar (Succ Zero))])
        ]
    )
        : conArgsUOrd ord xs kos es
conArgsUOrd (TagCo : _) _ [] _ = []
conArgsUOrd (TagTm : ord) xs kos (e : es) = eraseE e : conArgsUOrd ord xs kos es
conArgsUOrd (TagPrim : ord) xs kos (e : es) = ULam (shiftU Zero (eraseE e)) : conArgsUOrd ord xs kos es
conArgsUOrd (TagTm : _) _ _ [] = []
conArgsUOrd (TagPrim : _) _ _ [] = []

-- | The erasure of the canonical expression of a type is its erasure.
eraseUnreflect :: foreach (t :: Ty) -> eraseE (unreflect t) :~: eraseTy t
eraseUnreflect TMatchability = Refl
eraseUnreflect (TSolo _) = Refl
eraseUnreflect TMultiplicity = Refl
eraseUnreflect TMultOne = Refl
eraseUnreflect TMultMany = Refl
eraseUnreflect (TMultMul p q) = case eraseUnreflect p of
    Refl -> case eraseUnreflect q of
        Refl -> Refl
eraseUnreflect (TVar _) = Refl
eraseUnreflect (TPro _ _ _ fs) = case conArgsUOrdTagsTmTys fs of
    Refl -> Refl
eraseUnreflect (TTm _) = Refl
eraseUnreflect (TArr _ _ _ _ _) = Refl
eraseUnreflect (TAll _ _ _ _) = Refl
eraseUnreflect (THidden _) = Refl
eraseUnreflect (TExists _ _ _) = Refl
eraseUnreflect (TPi _ _ _ _ _) = Refl
eraseUnreflect (TCoArr _ _ _) = Refl
eraseUnreflect (TCoArrR _ _ _) = Refl
eraseUnreflect (TPrim _) = Refl
eraseUnreflect (TFam _ _) = Refl
eraseUnreflect (TCon _) = Refl
eraseUnreflect (TApp _ _) = Refl
eraseUnreflect (TCast _ _) = Refl
eraseUnreflect (TCApp _ _) = Refl
eraseUnreflect TSize = Refl
eraseUnreflect TExtSize = Refl
eraseUnreflect TSize0 = Refl
eraseUnreflect (TSizeUp i) = case eraseUnreflect i of Refl -> Refl
eraseUnreflect (TSizeMax i j) = case eraseUnreflect i of
    Refl -> case eraseUnreflect j of Refl -> Refl
eraseUnreflect (TSizeFin i) = case eraseUnreflect i of Refl -> Refl
eraseUnreflect TSizeInfty = Refl
eraseUnreflect (TSizeLt _ _ _) = Refl
eraseUnreflect (TSizeLe _ _ _) = Refl
eraseUnreflect (TSizeSub _ _) = Refl
eraseUnreflect (TDelayed _ _ _) = Refl
eraseUnreflect (TSizeArr _ _) = Refl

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
eraseShiftKind _ (KUnboxed _) = Refl
eraseShiftKind _ KType = Refl
eraseShiftKind c (KTy a) = case eraseShiftTy c a of
    Refl -> Refl
eraseShiftKind c (KFun m k1 k2) = case eraseShiftTy c m of
    Refl -> case eraseShiftKind c k1 of
        Refl -> case eraseShiftKind (Succ c) k2 of
            Refl -> Refl
eraseShiftKind c (KCoFun t1 t2 k) = case eraseShiftTy c t1 of
    Refl -> case eraseShiftTy c t2 of
        Refl -> case eraseShiftKind (Succ c) k of
            Refl -> Refl

-- | Erasure commutes with a shift.
eraseShiftTy :: foreach (c :: Nat) (t :: Ty) -> eraseTy (shiftTy c t) :~: shiftU c (eraseTy t)
eraseShiftTy _ TMatchability = Refl
eraseShiftTy c (TSolo a) = case eraseShiftTy c a of Refl -> Refl
eraseShiftTy _ TMultiplicity = Refl
eraseShiftTy _ TMultOne = Refl
eraseShiftTy _ TMultMany = Refl
eraseShiftTy c (TMultMul p q) = case eraseShiftTy c p of
    Refl -> case eraseShiftTy c q of
        Refl -> Refl
eraseShiftTy _ TSize = Refl
eraseShiftTy _ TExtSize = Refl
eraseShiftTy _ TSize0 = Refl
eraseShiftTy c (TSizeUp i) = case eraseShiftTy c i of Refl -> Refl
eraseShiftTy c (TSizeMax i j) = case eraseShiftTy c i of
    Refl -> case eraseShiftTy c j of Refl -> Refl
eraseShiftTy c (TSizeFin i) = case eraseShiftTy c i of Refl -> Refl
eraseShiftTy _ TSizeInfty = Refl
eraseShiftTy c (TSizeLt _ i j) = case eraseShiftTy c i of
    Refl -> case eraseShiftTy c j of Refl -> Refl
eraseShiftTy c (TSizeLe _ i j) = case eraseShiftTy c i of
    Refl -> case eraseShiftTy c j of Refl -> Refl
eraseShiftTy c (TSizeSub a b) = case eraseShiftTy c a of
    Refl -> case eraseShiftTy c b of Refl -> Refl
eraseShiftTy c (TDelayed _ i f) = case eraseShiftTy c i of
    Refl -> case eraseShiftTy c f of Refl -> Refl
eraseShiftTy c (TSizeArr p b) = case eraseShiftTy c p of
    Refl -> case eraseShiftTy c b of Refl -> Refl
eraseShiftTy _ (TVar _) = Refl
eraseShiftTy c (TArr _ m pi a b) = case eraseShiftTy c m of
    Refl -> case eraseShiftTy c pi of
        Refl -> case eraseShiftTy c a of
            Refl -> case eraseShiftTy c b of
                Refl -> case shiftShiftU (LEZero :: LE Zero c) (eraseTy b) of
                    Refl -> Refl
eraseShiftTy c (TAll _ m k b) = case eraseShiftTy c m of
    Refl -> case eraseShiftKind c k of
        Refl -> case eraseShiftTy (Succ c) b of
            Refl -> Refl
eraseShiftTy c (TExists _ k b) = case eraseShiftKind c k of
    Refl -> case eraseShiftTy (Succ c) b of
        Refl -> Refl
eraseShiftTy c (TPi _ _ pi a b) = case eraseShiftTy c pi of
    Refl -> case eraseShiftTy c a of
        Refl -> case eraseShiftTy (Succ c) b of
            Refl -> Refl
eraseShiftTy c (TCoArr t1 t2 b) = case eraseShiftTy c t1 of
    Refl -> case eraseShiftTy c t2 of
        Refl -> case eraseShiftTy (Succ c) b of
            Refl -> Refl
eraseShiftTy c (TCoArrR t1 t2 b) = case eraseShiftTy c t1 of
    Refl -> case eraseShiftTy c t2 of
        Refl -> case eraseShiftTy (Succ c) b of
            Refl -> Refl
eraseShiftTy _ (TPrim _) = Refl
eraseShiftTy c (TFam _ args) = case eraseShiftTys c args of Refl -> Refl
eraseShiftTy _ (TCon _) = Refl
eraseShiftTy c (TApp f a) = case eraseShiftTy c f of
    Refl -> case eraseShiftTy c a of
        Refl -> Refl
eraseShiftTy c (TCast t _) = eraseShiftTy c t
eraseShiftTy c (TCApp f _) = case eraseShiftTy c f of
    Refl -> Refl
eraseShiftTy c (TPro _ _ _ fs) = case eraseShiftTys c fs of
    Refl -> Refl
eraseShiftTy c (THidden pkg) = case eraseShiftE c pkg of Refl -> Refl
eraseShiftTy c (TTm e) = eraseShiftE c e

-- | 'eraseShiftTy' on each type of a list.
eraseShiftTys :: foreach (c :: Nat) (ts :: List Ty) -> eraseTys (shiftTys c ts) :~: shiftUs c (eraseTys ts)
eraseShiftTys _ [] = Refl
eraseShiftTys c (t : ts) = case eraseShiftTy c t of
    Refl -> case eraseShiftTys c ts of
        Refl -> Refl

-- | 'eraseShiftTy' for an expression.
eraseShiftE :: foreach (c :: Nat) (e :: Expr) -> eraseE (shiftE c e) :~: shiftU c (eraseE e)
eraseShiftE _ (EMatch _) = Refl
eraseShiftE _ EMultOne = Refl
eraseShiftE _ EMultMany = Refl
eraseShiftE c (EMultMul p q) = case eraseShiftE c p of
    Refl -> case eraseShiftE c q of
        Refl -> Refl
eraseShiftE _ ESize0 = Refl
eraseShiftE c (ESizeUp i) = case eraseShiftE c i of Refl -> Refl
eraseShiftE c (ESizeMax i j) = case eraseShiftE c i of
    Refl -> case eraseShiftE c j of Refl -> Refl
eraseShiftE c (ESizeFin i) = case eraseShiftE c i of Refl -> Refl
eraseShiftE _ ESizeInfty = Refl
eraseShiftE _ (EVar _) = Refl
eraseShiftE c (ELam _ _ _ b) = case eraseShiftE (Succ c) b of
    Refl -> Refl
eraseShiftE c (ELamR _ _ _ _ b) = case eraseShiftE (Succ c) b of
    Refl -> Refl
eraseShiftE c (ESolo e) = case eraseShiftE c e of
    Refl -> case shiftShiftU @Zero @c LEZero (eraseE e) of Refl -> Refl
eraseShiftE c (ECaseSolo e arm) = case eraseShiftE c e of
    Refl -> case eraseShiftE c arm of Refl -> Refl
eraseShiftE c (EIntAdd _ f a) = case eraseShiftE c f of
    Refl -> case eraseShiftE c a of
        Refl -> Refl
eraseShiftE c (EApp f a) = case eraseShiftE c f of
    Refl -> case eraseShiftE c a of
        Refl -> Refl
eraseShiftE c (ETLam _ _ b) = case eraseShiftE (Succ c) b of
    Refl -> Refl
eraseShiftE c (ETApp e t) = case eraseShiftE c e of
    Refl -> case eraseShiftTy c t of
        Refl -> Refl
eraseShiftE c (ECoLam _ _ b) = case eraseShiftE (Succ c) b of
    Refl -> Refl
eraseShiftE c (ECoLamR _ _ b) = case eraseShiftE (Succ c) b of
    Refl -> Refl
eraseShiftE c (ECoApp f _) = case eraseShiftE c f of
    Refl -> Refl
eraseShiftE c (ECoAppR f _) = case eraseShiftE c f of
    Refl -> Refl
eraseShiftE c (ECast e _) = eraseShiftE c e
eraseShiftE c (ECastR e _) = eraseShiftE c e
eraseShiftE c (ESubMult e _) = eraseShiftE c e
eraseShiftE _ (ELit _) = Refl
eraseShiftE c (EPack _ w e) = case eraseShiftTy c w of
    Refl -> case eraseShiftE c e of
        Refl -> Refl
eraseShiftE c (EObservedField _ pkg _) = case eraseShiftE c pkg of Refl -> Refl
eraseShiftE c (EPrivateField _ _ pkg) = case eraseShiftE c pkg of Refl -> Refl
eraseShiftE c (EObservedCase _ p q _ arms) = case eraseShiftE c p of
    Refl -> case eraseShiftE c q of
        Refl -> case eraseShiftEs (Succ (Succ c)) arms of
            Refl -> case shiftOpenUs c (UOpen (eraseE q) (UVar (Succ Zero))) (UOpen (eraseE p) (UVar Zero)) (eraseEs arms) of Refl -> Refl
eraseShiftE c (EUnpackNested _ p _ arms) = case eraseShiftE c p of
    Refl -> case eraseShiftEs (Succ (Succ c)) arms of
        Refl -> case shiftShiftUs (LEZero :: LE Zero (Succ (Succ (Succ c)))) (shiftUs (Succ Zero) (eraseEs arms)) of
            Refl -> case shiftShiftUs (LESucc LEZero :: LE (Succ Zero) (Succ (Succ c))) (eraseEs arms) of
                Refl -> Refl
eraseShiftE c (EUnpackCase _ pkg _ arms) = case eraseShiftE c pkg of
    Refl -> case eraseShiftEs (Succ c) arms of
        Refl -> case shiftShiftUs (LEZero :: LE Zero (Succ c)) (eraseEs arms) of
            Refl -> Refl
eraseShiftE c (EUnpack _ _ pkg _ body) = case eraseShiftE c pkg of
    Refl -> case eraseShiftE (Succ (Succ c)) body of
        Refl -> case shiftInstU (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero (UOpen (eraseE pkg) (UVar (Succ Zero)))) (eraseE body) of
            Refl -> case shiftShiftU (LEZero :: LE Zero c) (UOpen (eraseE pkg) (UVar (Succ Zero))) of
                Refl -> Refl
eraseShiftE c (EUnpackPack _ _ w e body) = case eraseShiftTy c w of
    Refl -> case eraseShiftE c e of
        Refl -> case eraseShiftE (Succ (Succ c)) body of
            Refl -> case shiftInstU (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero (eraseTy w)) (eraseE body) of
                Refl -> case shiftShiftU (LEZero :: LE Zero c) (eraseTy w) of
                    Refl -> Refl
eraseShiftE c (ECon _ _ _ ord xs kos es) = case shiftConArgsUOrd c ord xs kos es of
    Refl -> Refl
eraseShiftE c (ECaseMatch e _ m u) = case eraseShiftE c e of
    Refl -> case eraseShiftE c m of
        Refl -> case eraseShiftE c u of
            Refl -> Refl
eraseShiftE c (ECaseLit e _ _ alts def) = case eraseShiftE c e of
    Refl -> case eraseShiftEs (Succ c) alts of
        Refl -> case eraseShiftE (Succ c) def of
            Refl -> Refl
eraseShiftE c (ECase _ e _ alts) = case eraseShiftE c e of
    Refl -> case eraseShiftEs c alts of
        Refl -> Refl
eraseShiftE c (ECaseR _ _ e _ _ alts) = case eraseShiftE c e of
    Refl -> case eraseShiftEs c alts of
        Refl -> Refl
eraseShiftE c (ELet _ _ a b) = case eraseShiftE c a of
    Refl -> case eraseShiftE (Succ c) b of
        Refl -> Refl
eraseShiftE c (EFix _ e) = case eraseShiftE (Succ c) e of
    Refl -> Refl
eraseShiftE c (ETy t) = eraseShiftTy c t
eraseShiftE _ (EAbsurd _ _) = Refl
eraseShiftE c (ESizeOrdLam _ b) = case eraseShiftE (Succ c) b of Refl -> Refl
eraseShiftE c (ESizeSubLam _ _ b) = case eraseShiftE (Succ c) b of Refl -> Refl
eraseShiftE c (ESizeOrdApp f _) = case eraseShiftE c f of Refl -> Refl
eraseShiftE c (ESizeSubApp f _) = case eraseShiftE c f of Refl -> Refl
eraseShiftE c (EDelay _ _ _ g) = eraseShiftE c g
eraseShiftE c (EForce j _ d) = case eraseShiftE c d of
    Refl -> case eraseShiftTy c j of Refl -> Refl
eraseShiftE c (ECoerceSize e _) = eraseShiftE c e

-- | A shift moves into the erasures of the arguments of a constructor.
shiftConArgsUOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    conArgsUOrd ord (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: shiftUs c (conArgsUOrd ord xs kos es)
shiftConArgsUOrd _ [] _ _ _ = Refl
shiftConArgsUOrd c (TagTy : ord) (x : xs) kos es = case eraseShiftTy c x of
    Refl -> case shiftConArgsUOrd c ord xs kos es of
        Refl -> Refl
shiftConArgsUOrd _ (TagTy : _) [] _ _ = Refl
shiftConArgsUOrd c (TagTyK : ord) (x : xs) kos es = case eraseShiftTy c x of
    Refl -> case shiftConArgsUOrd c ord xs kos es of
        Refl -> Refl
shiftConArgsUOrd _ (TagTyK : _) [] _ _ = Refl
shiftConArgsUOrd c (TagTyArr : ord) (x : xs) kos es = case eraseShiftTy c x of
    Refl -> case shiftConArgsUOrd c ord xs kos es of
        Refl -> Refl
shiftConArgsUOrd _ (TagTyArr : _) [] _ _ = Refl
shiftConArgsUOrd c (TagCo : ord) xs (_ : kos) es = case shiftConArgsUOrd c ord xs kos es of
    Refl -> Refl
shiftConArgsUOrd _ (TagCo : _) _ [] _ = Refl
shiftConArgsUOrd c (TagTm : ord) xs kos (e : es) = case eraseShiftE c e of
    Refl -> case shiftConArgsUOrd c ord xs kos es of
        Refl -> Refl
shiftConArgsUOrd c (TagPrim : ord) xs kos (e : es) = case eraseShiftE c e of
    Refl -> case shiftConArgsUOrd c ord xs kos es of
        Refl -> case shiftShiftU (LEZero :: LE Zero c) (eraseE e) of Refl -> Refl
shiftConArgsUOrd _ (TagTm : _) _ _ [] = Refl
shiftConArgsUOrd _ (TagPrim : _) _ _ [] = Refl

-- | 'eraseShiftE' on each expression of a list.
eraseShiftEs :: foreach (c :: Nat) (es :: List Expr) -> eraseEs (shiftEs c es) :~: shiftUs c (eraseEs es)
eraseShiftEs _ [] = Refl
eraseShiftEs c (e : es) = case eraseShiftE c e of
    Refl -> case eraseShiftEs c es of
        Refl -> Refl

-- | Erasure of a kind commutes with a coherent substitution.
eraseSubstKind ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Kind) ->
    eraseKind (substKind c (cohEvidence k0 e0) k) :~: substU c (eraseE e0) (eraseKind k)
eraseSubstKind _ _ _ (KUnboxed _) = Refl
eraseSubstKind _ _ _ KType = Refl
eraseSubstKind c k0 e0 (KTy a) = case eraseSubstTy c k0 e0 a of
    Refl -> Refl
eraseSubstKind c k0 e0 (KFun m k1 k2) = case eraseSubstTy c k0 e0 m of
    Refl -> case shiftCohEvidence Zero k0 e0 of
        Refl -> case eraseSubstKind c k0 e0 k1 of
            Refl -> case eraseSubstKind (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) k2 of
                Refl -> case eraseShiftE Zero e0 of
                    Refl -> Refl
eraseSubstKind c k0 e0 (KCoFun t1 t2 k) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case eraseSubstTy c k0 e0 t1 of
        Refl -> case eraseSubstTy c k0 e0 t2 of
            Refl -> case eraseSubstKind (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) k of
                Refl -> case eraseShiftE Zero e0 of
                    Refl -> Refl

-- | Erasure commutes with a coherent substitution.
eraseSubstTy ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (t :: Ty) ->
    eraseTy (substTy c (cohEvidence k0 e0) t) :~: substU c (eraseE e0) (eraseTy t)
eraseSubstTy _ _ _ TMatchability = Refl
eraseSubstTy c k0 e0 (TSolo a) = case eraseSubstTy c k0 e0 a of Refl -> Refl
eraseSubstTy _ _ _ TMultiplicity = Refl
eraseSubstTy _ _ _ TMultOne = Refl
eraseSubstTy _ _ _ TMultMany = Refl
eraseSubstTy c k0 e0 (TMultMul p q) = case eraseSubstTy c k0 e0 p of
    Refl -> case eraseSubstTy c k0 e0 q of
        Refl -> Refl
eraseSubstTy _ _ _ TSize = Refl
eraseSubstTy _ _ _ TExtSize = Refl
eraseSubstTy _ _ _ TSize0 = Refl
eraseSubstTy c k0 e0 (TSizeUp i) = case eraseSubstTy c k0 e0 i of Refl -> Refl
eraseSubstTy c k0 e0 (TSizeMax i j) = case eraseSubstTy c k0 e0 i of
    Refl -> case eraseSubstTy c k0 e0 j of Refl -> Refl
eraseSubstTy c k0 e0 (TSizeFin i) = case eraseSubstTy c k0 e0 i of Refl -> Refl
eraseSubstTy _ _ _ TSizeInfty = Refl
eraseSubstTy c k0 e0 (TSizeLt _ i j) = case eraseSubstTy c k0 e0 i of
    Refl -> case eraseSubstTy c k0 e0 j of Refl -> Refl
eraseSubstTy c k0 e0 (TSizeLe _ i j) = case eraseSubstTy c k0 e0 i of
    Refl -> case eraseSubstTy c k0 e0 j of Refl -> Refl
eraseSubstTy c k0 e0 (TSizeSub a b) = case eraseSubstTy c k0 e0 a of
    Refl -> case eraseSubstTy c k0 e0 b of Refl -> Refl
eraseSubstTy c k0 e0 (TDelayed _ i f) = case eraseSubstTy c k0 e0 i of
    Refl -> case eraseSubstTy c k0 e0 f of Refl -> Refl
eraseSubstTy c k0 e0 (TSizeArr p b) = case eraseSubstTy c k0 e0 p of
    Refl -> case eraseSubstTy c k0 e0 b of Refl -> Refl
eraseSubstTy c k0 e0 (TVar x) = eraseVarTy k0 e0 (thick c x)
eraseSubstTy c k0 e0 (TArr _ m pi a b) = case eraseSubstTy c k0 e0 m of
    Refl -> case eraseSubstTy c k0 e0 pi of
        Refl -> case eraseSubstTy c k0 e0 a of
            Refl -> case eraseSubstTy c k0 e0 b of
                Refl -> case shiftSubstU Zero c LEZero (eraseE e0) (eraseTy b) of
                    Refl -> Refl
eraseSubstTy c k0 e0 (TAll _ m k b) = case eraseSubstTy c k0 e0 m of
    Refl -> case shiftCohEvidence Zero k0 e0 of
        Refl -> case eraseSubstKind c k0 e0 k of
            Refl -> case eraseSubstTy (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) b of
                Refl -> case eraseShiftE Zero e0 of
                    Refl -> Refl
eraseSubstTy c k0 e0 (TExists _ k b) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case eraseSubstKind c k0 e0 k of
        Refl -> case eraseSubstTy (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) b of
            Refl -> case eraseShiftE Zero e0 of
                Refl -> Refl
eraseSubstTy c k0 e0 (TPi _ _ pi a b) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case eraseSubstTy c k0 e0 pi of
        Refl -> case eraseSubstTy c k0 e0 a of
            Refl -> case eraseSubstTy (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) b of
                Refl -> case eraseShiftE Zero e0 of
                    Refl -> Refl
eraseSubstTy c k0 e0 (TCoArr t1 t2 b) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case eraseSubstTy c k0 e0 t1 of
        Refl -> case eraseSubstTy c k0 e0 t2 of
            Refl -> case eraseSubstTy (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) b of
                Refl -> case eraseShiftE Zero e0 of
                    Refl -> Refl
eraseSubstTy c k0 e0 (TCoArrR t1 t2 b) = case shiftCohEvidence Zero k0 e0 of
    Refl -> case eraseSubstTy c k0 e0 t1 of
        Refl -> case eraseSubstTy c k0 e0 t2 of
            Refl -> case eraseSubstTy (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) b of
                Refl -> case eraseShiftE Zero e0 of
                    Refl -> Refl
eraseSubstTy _ _ _ (TPrim _) = Refl
eraseSubstTy c k0 e0 (TFam _ args) = case eraseSubstTys c k0 e0 args of Refl -> Refl
eraseSubstTy _ _ _ (TCon _) = Refl
eraseSubstTy c k0 e0 (TApp f a) = case eraseSubstTy c k0 e0 f of
    Refl -> case eraseSubstTy c k0 e0 a of
        Refl -> Refl
eraseSubstTy c k0 e0 (TCast t _) = eraseSubstTy c k0 e0 t
eraseSubstTy c k0 e0 (TCApp f _) = case eraseSubstTy c k0 e0 f of
    Refl -> Refl
eraseSubstTy c k0 e0 (TPro _ _ _ fs) = case eraseSubstTys c k0 e0 fs of
    Refl -> Refl
eraseSubstTy c k0 e0 (THidden pkg) = case eraseSubstE c k0 e0 pkg of Refl -> Refl
eraseSubstTy c k0 e0 (TTm e) = eraseSubstE c k0 e0 e

-- | The variable case of 'eraseSubstTy'.
eraseVarTy ::
    foreach (k0 :: RArg) (e0 :: Expr) (m :: Maybe Nat) ->
    eraseTy (substVar (cohEvidence k0 e0) m) :~: substVarU (eraseE e0) m
eraseVarTy _ e0 Nothing = eraseReflect e0
eraseVarTy _ _ (Just _) = Refl

-- | 'eraseSubstTy' on each type of a list.
eraseSubstTys ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (ts :: List Ty) ->
    eraseTys (substTys c (cohEvidence k0 e0) ts) :~: substUs c (eraseE e0) (eraseTys ts)
eraseSubstTys _ _ _ [] = Refl
eraseSubstTys c k0 e0 (t : ts) = case eraseSubstTy c k0 e0 t of
    Refl -> case eraseSubstTys c k0 e0 ts of
        Refl -> Refl

-- | 'eraseSubstTy' for an expression.
eraseSubstE ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    eraseE (substE c (cohEvidence k0 e0) e) :~: substU c (eraseE e0) (eraseE e)
eraseSubstE _ _ _ (EMatch _) = Refl
eraseSubstE _ _ _ EMultOne = Refl
eraseSubstE _ _ _ EMultMany = Refl
eraseSubstE c k0 e0 (EMultMul p q) = case eraseSubstE c k0 e0 p of
    Refl -> case eraseSubstE c k0 e0 q of
        Refl -> Refl
eraseSubstE _ _ _ ESize0 = Refl
eraseSubstE c k0 e0 (ESizeUp i) = case eraseSubstE c k0 e0 i of Refl -> Refl
eraseSubstE c k0 e0 (ESizeMax i j) = case eraseSubstE c k0 e0 i of
    Refl -> case eraseSubstE c k0 e0 j of Refl -> Refl
eraseSubstE c k0 e0 (ESizeFin i) = case eraseSubstE c k0 e0 i of Refl -> Refl
eraseSubstE _ _ _ ESizeInfty = Refl
eraseSubstE c k0 e0 (EVar x) = eraseVarE k0 e0 (thick c x)
eraseSubstE c k0 e0 (ELam _ _ _ b) = case underE c k0 e0 b of
    Refl -> Refl
eraseSubstE c k0 e0 (ELamR _ _ _ _ b) = case underE c k0 e0 b of
    Refl -> Refl
eraseSubstE c k0 e0 (ESolo e) = case eraseSubstE c k0 e0 e of
    Refl -> case shiftSubstU Zero c LEZero (eraseE e0) (eraseE e) of Refl -> Refl
eraseSubstE c k0 e0 (ECaseSolo e arm) = case eraseSubstE c k0 e0 e of
    Refl -> case eraseSubstE c k0 e0 arm of Refl -> Refl
eraseSubstE c k0 e0 (EIntAdd _ f a) = case eraseSubstE c k0 e0 f of
    Refl -> case eraseSubstE c k0 e0 a of
        Refl -> Refl
eraseSubstE c k0 e0 (EApp f a) = case eraseSubstE c k0 e0 f of
    Refl -> case eraseSubstE c k0 e0 a of
        Refl -> Refl
eraseSubstE c k0 e0 (ETLam _ _ b) = case underE c k0 e0 b of
    Refl -> Refl
eraseSubstE c k0 e0 (ETApp e t) = case eraseSubstE c k0 e0 e of
    Refl -> case eraseSubstTy c k0 e0 t of
        Refl -> Refl
eraseSubstE c k0 e0 (ECoLam _ _ b) = case underE c k0 e0 b of
    Refl -> Refl
eraseSubstE c k0 e0 (ECoLamR _ _ b) = case underE c k0 e0 b of
    Refl -> Refl
eraseSubstE c k0 e0 (ECoApp f _) = case eraseSubstE c k0 e0 f of
    Refl -> Refl
eraseSubstE c k0 e0 (ECoAppR f _) = case eraseSubstE c k0 e0 f of
    Refl -> Refl
eraseSubstE c k0 e0 (ECast e _) = eraseSubstE c k0 e0 e
eraseSubstE c k0 e0 (ECastR e _) = eraseSubstE c k0 e0 e
eraseSubstE c k0 e0 (ESubMult e _) = eraseSubstE c k0 e0 e
eraseSubstE _ _ _ (ELit _) = Refl
eraseSubstE c k0 e0 (EPack _ w e) = case eraseSubstTy c k0 e0 w of
    Refl -> case eraseSubstE c k0 e0 e of
        Refl -> Refl
eraseSubstE c k0 e0 (EObservedField _ pkg _) = case eraseSubstE c k0 e0 pkg of Refl -> Refl
eraseSubstE c k0 e0 (EPrivateField _ _ pkg) = case eraseSubstE c k0 e0 pkg of Refl -> Refl
eraseSubstE c k0 e0 (EObservedCase _ p q _ arms) = case eraseSubstE c k0 e0 p of
    Refl -> case eraseSubstE c k0 e0 q of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
                Refl -> case eraseSubstEs (Succ (Succ c)) (shiftRArg Zero (shiftRArg Zero k0)) (shiftE Zero (shiftE Zero e0)) arms of
                    Refl -> case eraseShiftE Zero (shiftE Zero e0) of
                        Refl -> case eraseShiftE Zero e0 of
                            Refl -> case substOpenUs c (eraseE e0) (UOpen (eraseE q) (UVar (Succ Zero))) (UOpen (eraseE p) (UVar Zero)) (eraseEs arms) of Refl -> Refl
eraseSubstE c k0 e0 (EUnpackNested _ p _ arms) = case eraseSubstE c k0 e0 p of
    Refl -> case shiftCohEvidence Zero k0 e0 of
        Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
            Refl -> case eraseSubstEs (Succ (Succ c)) (shiftRArg Zero (shiftRArg Zero k0)) (shiftE Zero (shiftE Zero e0)) arms of
                Refl -> case eraseShiftE Zero (shiftE Zero e0) of
                    Refl -> case eraseShiftE Zero e0 of
                        Refl -> case substNestedShifts c (eraseE e0) (eraseEs arms) of
                            Refl -> Refl
eraseSubstE c k0 e0 (EUnpackCase _ pkg _ arms) = case eraseSubstE c k0 e0 pkg of
    Refl -> case shiftCohEvidence Zero k0 e0 of
        Refl -> case eraseSubstEs (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) arms of
            Refl -> case eraseShiftE Zero e0 of
                Refl -> case shiftSubstUs Zero (Succ c) LEZero (shiftU Zero (eraseE e0)) (eraseEs arms) of
                    Refl -> Refl
eraseSubstE c k0 e0 (EUnpack _ _ pkg _ body) = case eraseSubstE c k0 e0 pkg of
    Refl -> case shiftCohEvidence Zero k0 e0 of
        Refl -> case underE (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) body of
            Refl -> case eraseShiftE Zero e0 of
                Refl -> case substSubstU
                    (Succ Zero)
                    (Succ c)
                    (LESucc LEZero)
                    (shiftU Zero (eraseE e0))
                    (shiftU Zero (UOpen (eraseE pkg) (UVar (Succ Zero))))
                    (eraseE body) of
                    Refl -> case shiftSubstU Zero c LEZero (eraseE e0) (UOpen (eraseE pkg) (UVar (Succ Zero))) of
                        Refl -> case shiftShiftU (LEZero :: LE Zero Zero) (eraseE e0) of
                            Refl -> Refl
eraseSubstE c k0 e0 (EUnpackPack _ _ w e body) = case eraseSubstTy c k0 e0 w of
    Refl -> case eraseSubstE c k0 e0 e of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case underE (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) body of
                Refl -> case eraseShiftE Zero e0 of
                    Refl -> case substSubstU
                        (Succ Zero)
                        (Succ c)
                        (LESucc LEZero)
                        (shiftU Zero (eraseE e0))
                        (shiftU Zero (eraseTy w))
                        (eraseE body) of
                        Refl -> case shiftSubstU Zero c LEZero (eraseE e0) (eraseTy w) of
                            Refl -> case shiftShiftU (LEZero :: LE Zero Zero) (eraseE e0) of
                                Refl -> Refl
eraseSubstE c k0 e0 (ECon _ _ _ ord xs kos es) = case substConArgsUOrd c k0 e0 ord xs kos es of
    Refl -> Refl
eraseSubstE c k0 e0 (ECaseMatch e _ m u) = case eraseSubstE c k0 e0 e of
    Refl -> case eraseSubstE c k0 e0 m of
        Refl -> case eraseSubstE c k0 e0 u of
            Refl -> Refl
eraseSubstE c k0 e0 (ECaseLit e _ _ alts def) = case eraseSubstE c k0 e0 e of
    Refl -> case underE c k0 e0 def of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case eraseSubstEs (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) alts of
                Refl -> case eraseShiftE Zero e0 of
                    Refl -> Refl
eraseSubstE c k0 e0 (ECase _ e _ alts) = case eraseSubstE c k0 e0 e of
    Refl -> case eraseSubstEs c k0 e0 alts of
        Refl -> Refl
eraseSubstE c k0 e0 (ECaseR _ _ e _ _ alts) = case eraseSubstE c k0 e0 e of
    Refl -> case eraseSubstEs c k0 e0 alts of
        Refl -> Refl
eraseSubstE c k0 e0 (ELet _ _ a b) = case eraseSubstE c k0 e0 a of
    Refl -> case underE c k0 e0 b of
        Refl -> Refl
eraseSubstE c k0 e0 (EFix _ e) = case underE c k0 e0 e of
    Refl -> Refl
eraseSubstE c k0 e0 (ETy t) = eraseSubstTy c k0 e0 t
eraseSubstE _ _ _ (EAbsurd _ _) = Refl
eraseSubstE c k0 e0 (ESizeOrdLam _ b) = case underE c k0 e0 b of Refl -> Refl
eraseSubstE c k0 e0 (ESizeSubLam _ _ b) = case underE c k0 e0 b of Refl -> Refl
eraseSubstE c k0 e0 (ESizeOrdApp f _) = case eraseSubstE c k0 e0 f of Refl -> Refl
eraseSubstE c k0 e0 (ESizeSubApp f _) = case eraseSubstE c k0 e0 f of Refl -> Refl
eraseSubstE c k0 e0 (EDelay _ _ _ g) = eraseSubstE c k0 e0 g
eraseSubstE c k0 e0 (EForce j _ d) = case eraseSubstE c k0 e0 d of
    Refl -> case eraseSubstTy c k0 e0 j of Refl -> Refl
eraseSubstE c k0 e0 (ECoerceSize e _) = eraseSubstE c k0 e0 e

-- | 'eraseSubstE' under one binder.
underE ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (b :: Expr) ->
    eraseE (substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) :~: substU (Succ c) (shiftU Zero (eraseE e0)) (eraseE b)
underE c k0 e0 b = case shiftCohEvidence Zero k0 e0 of
    Refl -> case eraseSubstE (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) b of
        Refl -> case eraseShiftE Zero e0 of
            Refl -> Refl

-- | The variable case of 'eraseSubstE'.
eraseVarE ::
    foreach (k0 :: RArg) (e0 :: Expr) (m :: Maybe Nat) ->
    eraseE (substEVar (cohEvidence k0 e0) m) :~: substVarU (eraseE e0) m
eraseVarE _ _ Nothing = Refl
eraseVarE _ _ (Just _) = Refl

-- | 'eraseSubstE' on each expression of a list.
eraseSubstEs ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (es :: List Expr) ->
    eraseEs (substEs c (cohEvidence k0 e0) es) :~: substUs c (eraseE e0) (eraseEs es)
eraseSubstEs _ _ _ [] = Refl
eraseSubstEs c k0 e0 (e : es) = case eraseSubstE c k0 e0 e of
    Refl -> case eraseSubstEs c k0 e0 es of
        Refl -> Refl

-- | A substitution moves into the erasures of the arguments of a constructor.
substConArgsUOrd ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    conArgsUOrd ord (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
        :~: substUs c (eraseE e0) (conArgsUOrd ord xs kos es)
substConArgsUOrd _ _ _ [] _ _ _ = Refl
substConArgsUOrd c k0 e0 (TagTy : ord) (x : xs) kos es = case eraseSubstTy c k0 e0 x of
    Refl -> case substConArgsUOrd c k0 e0 ord xs kos es of
        Refl -> Refl
substConArgsUOrd _ _ _ (TagTy : _) [] _ _ = Refl
substConArgsUOrd c k0 e0 (TagTyK : ord) (x : xs) kos es = case eraseSubstTy c k0 e0 x of
    Refl -> case substConArgsUOrd c k0 e0 ord xs kos es of
        Refl -> Refl
substConArgsUOrd _ _ _ (TagTyK : _) [] _ _ = Refl
substConArgsUOrd c k0 e0 (TagTyArr : ord) (x : xs) kos es = case eraseSubstTy c k0 e0 x of
    Refl -> case substConArgsUOrd c k0 e0 ord xs kos es of
        Refl -> Refl
substConArgsUOrd _ _ _ (TagTyArr : _) [] _ _ = Refl
substConArgsUOrd c k0 e0 (TagCo : ord) xs (_ : kos) es = case substConArgsUOrd c k0 e0 ord xs kos es of
    Refl -> Refl
substConArgsUOrd _ _ _ (TagCo : _) _ [] _ = Refl
substConArgsUOrd c k0 e0 (TagTm : ord) xs kos (e : es) = case eraseSubstE c k0 e0 e of
    Refl -> case substConArgsUOrd c k0 e0 ord xs kos es of
        Refl -> Refl
substConArgsUOrd c k0 e0 (TagPrim : ord) xs kos (e : es) = case eraseSubstE c k0 e0 e of
    Refl -> case substConArgsUOrd c k0 e0 ord xs kos es of
        Refl -> case shiftSubstU Zero c LEZero (eraseE e0) (eraseE e) of Refl -> Refl
substConArgsUOrd _ _ _ (TagTm : _) _ _ [] = Refl
substConArgsUOrd _ _ _ (TagPrim : _) _ _ [] = Refl

-- | Erasure of the type of an entry matches 'nthU' on 'eraseArgs'.
eraseArgAt :: foreach (ts :: List Arg) (p :: Nat) -> eraseTy (argTy (argAt ts p)) :~: nthU (eraseArgs ts) p
eraseArgAt [] _ = Refl
eraseArgAt (_ : _) Zero = Refl
eraseArgAt (_ : ts) (Succ p) = eraseArgAt ts p

-- | Erasure commutes with 'shiftArgs'.
eraseShiftArgs :: foreach (c :: Nat) (ts :: List Arg) -> eraseArgs (shiftArgs c ts) :~: shiftUs c (eraseArgs ts)
eraseShiftArgs _ [] = Refl
eraseShiftArgs c (ArgTy t : ts) = case eraseShiftTy c t of
    Refl -> case eraseShiftArgs c ts of
        Refl -> Refl
eraseShiftArgs c (ArgCo _ : ts) = case eraseShiftTy c unitBody of
    Refl -> case eraseShiftArgs c ts of
        Refl -> Refl

-- | 'eraseArgs' of type entries is 'eraseTys'.
eraseTyArgs :: foreach (ts :: List Ty) -> eraseArgs (tyArgs ts) :~: eraseTys ts
eraseTyArgs [] = Refl
eraseTyArgs (_ : ts) = case eraseTyArgs ts of
    Refl -> Refl

-- | Erasure commutes with 'substParamsKindD'.
eraseSubstParamsKindD ::
    foreach (d :: Nat) (ts :: List Arg) (k :: Kind) ->
    eraseKind (substParamsKindD d ts k) :~: substParamsU (eraseArgs ts) (eraseKind k)
eraseSubstParamsKindD _ _ (KUnboxed _) = Refl
eraseSubstParamsKindD _ _ KType = Refl
eraseSubstParamsKindD d ts (KTy a) = case eraseSubstParamsD d ts a of
    Refl -> Refl
eraseSubstParamsKindD d ts (KFun m k1 k2) = case eraseSubstParamsD d ts m of
    Refl -> case eraseSubstParamsKindD d ts k1 of
        Refl -> case eraseSubstParamsKindD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) k2 of
            Refl -> case eraseShiftArgs Zero ts of
                Refl -> Refl
eraseSubstParamsKindD d ts (KCoFun t1 t2 k) = case eraseSubstParamsD d ts t1 of
    Refl -> case eraseSubstParamsD d ts t2 of
        Refl -> case eraseSubstParamsKindD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) k of
            Refl -> case eraseShiftArgs Zero ts of
                Refl -> Refl

-- | Erasure commutes with 'substParamsD'.
eraseSubstParamsD ::
    foreach (d :: Nat) (ts :: List Arg) (t :: Ty) ->
    eraseTy (substParamsD d ts t) :~: substParamsU (eraseArgs ts) (eraseTy t)
eraseSubstParamsD _ _ TMatchability = Refl
eraseSubstParamsD d ts (TSolo a) = case eraseSubstParamsD d ts a of Refl -> Refl
eraseSubstParamsD _ _ TMultiplicity = Refl
eraseSubstParamsD _ _ TMultOne = Refl
eraseSubstParamsD _ _ TMultMany = Refl
eraseSubstParamsD d ts (TMultMul p q) = case eraseSubstParamsD d ts p of
    Refl -> case eraseSubstParamsD d ts q of
        Refl -> Refl
eraseSubstParamsD _ _ TSize = Refl
eraseSubstParamsD _ _ TExtSize = Refl
eraseSubstParamsD _ _ TSize0 = Refl
eraseSubstParamsD d ts (TSizeUp i) = case eraseSubstParamsD d ts i of Refl -> Refl
eraseSubstParamsD d ts (TSizeMax i j) = case eraseSubstParamsD d ts i of
    Refl -> case eraseSubstParamsD d ts j of Refl -> Refl
eraseSubstParamsD d ts (TSizeFin i) = case eraseSubstParamsD d ts i of Refl -> Refl
eraseSubstParamsD _ _ TSizeInfty = Refl
eraseSubstParamsD d ts (TSizeLt _ i j) = case eraseSubstParamsD d ts i of
    Refl -> case eraseSubstParamsD d ts j of Refl -> Refl
eraseSubstParamsD d ts (TSizeLe _ i j) = case eraseSubstParamsD d ts i of
    Refl -> case eraseSubstParamsD d ts j of Refl -> Refl
eraseSubstParamsD d ts (TSizeSub a b) = case eraseSubstParamsD d ts a of
    Refl -> case eraseSubstParamsD d ts b of Refl -> Refl
eraseSubstParamsD d ts (TDelayed _ i f) = case eraseSubstParamsD d ts i of
    Refl -> case eraseSubstParamsD d ts f of Refl -> Refl
eraseSubstParamsD d ts (TSizeArr p b) = case eraseSubstParamsD d ts p of
    Refl -> case eraseSubstParamsD d ts b of Refl -> Refl
eraseSubstParamsD _ ts (TVar p) = eraseArgAt ts p
eraseSubstParamsD d ts (TArr _ m pi a b) = case eraseSubstParamsD d ts m of
    Refl -> case eraseSubstParamsD d ts pi of
        Refl -> case eraseSubstParamsD d ts a of
            Refl -> case eraseSubstParamsD d ts b of
                Refl -> case paramsWeakenU (eraseArgs ts) (eraseTy b) of
                    Refl -> Refl
eraseSubstParamsD d ts (TAll _ m k b) = case eraseSubstParamsD d ts m of
    Refl -> case eraseSubstParamsKindD d ts k of
        Refl -> case eraseSubstParamsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
            Refl -> case eraseShiftArgs Zero ts of
                Refl -> Refl
eraseSubstParamsD d ts (TExists _ k b) = case eraseSubstParamsKindD d ts k of
    Refl -> case eraseSubstParamsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
        Refl -> case eraseShiftArgs Zero ts of
            Refl -> Refl
eraseSubstParamsD d ts (TPi _ _ pi a b) = case eraseSubstParamsD d ts pi of
    Refl -> case eraseSubstParamsD d ts a of
        Refl -> case eraseSubstParamsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
            Refl -> case eraseShiftArgs Zero ts of
                Refl -> Refl
eraseSubstParamsD d ts (TCoArr t1 t2 b) = case eraseSubstParamsD d ts t1 of
    Refl -> case eraseSubstParamsD d ts t2 of
        Refl -> case eraseSubstParamsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
            Refl -> case eraseShiftArgs Zero ts of
                Refl -> Refl
eraseSubstParamsD d ts (TCoArrR t1 t2 b) = case eraseSubstParamsD d ts t1 of
    Refl -> case eraseSubstParamsD d ts t2 of
        Refl -> case eraseSubstParamsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
            Refl -> case eraseShiftArgs Zero ts of
                Refl -> Refl
eraseSubstParamsD _ _ (TPrim _) = Refl
eraseSubstParamsD d ts (TFam _ args) = case eraseSubstParamsListD d ts args of Refl -> Refl
eraseSubstParamsD _ _ (TCon _) = Refl
eraseSubstParamsD d ts (TApp f a) = case eraseSubstParamsD d ts f of
    Refl -> case eraseSubstParamsD d ts a of
        Refl -> Refl
eraseSubstParamsD d ts (TCast t _) = eraseSubstParamsD d ts t
eraseSubstParamsD d ts (TCApp f _) = case eraseSubstParamsD d ts f of
    Refl -> Refl
eraseSubstParamsD d ts (TPro _ _ _ fs) = case eraseSubstParamsListD d ts fs of
    Refl -> Refl
eraseSubstParamsD d ts (THidden pkg) = case eraseSubstParamsED d ts pkg of Refl -> Refl
eraseSubstParamsD d ts (TTm e) = eraseSubstParamsED d ts e

-- | 'eraseSubstParamsD' on a list of types.
eraseSubstParamsListD ::
    foreach (d :: Nat) (ts :: List Arg) (us :: List Ty) ->
    eraseTys (substParamsListD d ts us) :~: substParamsUs (eraseArgs ts) (eraseTys us)
eraseSubstParamsListD _ _ [] = Refl
eraseSubstParamsListD d ts (u : us) = case eraseSubstParamsD d ts u of
    Refl -> case eraseSubstParamsListD d ts us of
        Refl -> Refl

-- | Erasure commutes with 'substParamsED'.
eraseSubstParamsED ::
    foreach (d :: Nat) (ts :: List Arg) (e :: Expr) ->
    eraseE (substParamsED d ts e) :~: substParamsU (eraseArgs ts) (eraseE e)
eraseSubstParamsED _ _ (EMatch _) = Refl
eraseSubstParamsED _ _ EMultOne = Refl
eraseSubstParamsED _ _ EMultMany = Refl
eraseSubstParamsED d ts (EMultMul p q) = case eraseSubstParamsED d ts p of
    Refl -> case eraseSubstParamsED d ts q of
        Refl -> Refl
eraseSubstParamsED _ _ ESize0 = Refl
eraseSubstParamsED d ts (ESizeUp i) = case eraseSubstParamsED d ts i of Refl -> Refl
eraseSubstParamsED d ts (ESizeMax i j) = case eraseSubstParamsED d ts i of
    Refl -> case eraseSubstParamsED d ts j of Refl -> Refl
eraseSubstParamsED d ts (ESizeFin i) = case eraseSubstParamsED d ts i of Refl -> Refl
eraseSubstParamsED _ _ ESizeInfty = Refl
eraseSubstParamsED _ ts (EVar p) = case eraseUnreflect (argTy (argAt ts p)) of
    Refl -> eraseArgAt ts p
eraseSubstParamsED d ts (ELam _ _ _ b) = case eraseSubstParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
    Refl -> case eraseShiftArgs Zero ts of
        Refl -> Refl
eraseSubstParamsED d ts (ELamR _ _ _ _ b) = case eraseSubstParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
    Refl -> case eraseShiftArgs Zero ts of
        Refl -> Refl
eraseSubstParamsED d ts (ESolo e) = case eraseSubstParamsED d ts e of
    Refl -> case paramsWeakenU (eraseArgs ts) (eraseE e) of Refl -> Refl
eraseSubstParamsED d ts (ECaseSolo e arm) = case eraseSubstParamsED d ts e of
    Refl -> case eraseSubstParamsED d ts arm of Refl -> Refl
eraseSubstParamsED d ts (EIntAdd _ f a) = case eraseSubstParamsED d ts f of
    Refl -> case eraseSubstParamsED d ts a of
        Refl -> Refl
eraseSubstParamsED d ts (EApp f a) = case eraseSubstParamsED d ts f of
    Refl -> case eraseSubstParamsED d ts a of
        Refl -> Refl
eraseSubstParamsED d ts (ETLam _ _ b) = case eraseSubstParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
    Refl -> case eraseShiftArgs Zero ts of
        Refl -> Refl
eraseSubstParamsED d ts (ETApp e t) = case eraseSubstParamsED d ts e of
    Refl -> case eraseSubstParamsD d ts t of
        Refl -> Refl
eraseSubstParamsED d ts (ECoLam _ _ b) = case eraseSubstParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
    Refl -> case eraseShiftArgs Zero ts of
        Refl -> Refl
eraseSubstParamsED d ts (ECoLamR _ _ b) = case eraseSubstParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
    Refl -> case eraseShiftArgs Zero ts of
        Refl -> Refl
eraseSubstParamsED d ts (ECoApp f _) = case eraseSubstParamsED d ts f of
    Refl -> Refl
eraseSubstParamsED d ts (ECoAppR f _) = case eraseSubstParamsED d ts f of
    Refl -> Refl
eraseSubstParamsED d ts (ECast e _) = eraseSubstParamsED d ts e
eraseSubstParamsED d ts (ECastR e _) = eraseSubstParamsED d ts e
eraseSubstParamsED d ts (ESubMult e _) = eraseSubstParamsED d ts e
eraseSubstParamsED _ _ (ELit _) = Refl
eraseSubstParamsED d ts (EPack _ w e) = case eraseSubstParamsD d ts w of
    Refl -> case eraseSubstParamsED d ts e of
        Refl -> Refl
eraseSubstParamsED d ts (EObservedField _ pkg _) = case eraseSubstParamsED d ts pkg of Refl -> Refl
eraseSubstParamsED d ts (EPrivateField _ _ pkg) = case eraseSubstParamsED d ts pkg of Refl -> Refl
eraseSubstParamsED d ts (EObservedCase _ p q _ arms) =
    let ts1 = ArgTy (TVar Zero) : shiftArgs Zero ts
        us = eraseArgs ts
        x = UOpen (eraseE p) (UVar Zero)
        w = UOpen (eraseE q) (UVar (Succ Zero))
     in case eraseSubstParamsED d ts p of
            Refl -> case eraseSubstParamsED d ts q of
                Refl -> case eraseSubstParamsEsD (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero ts1) arms of
                    Refl -> case eraseShiftArgs Zero ts1 of
                        Refl -> case eraseShiftArgs Zero ts of
                            Refl -> case paramsObservedArms us w x (eraseEs arms) of
                                Refl -> case openParamsArms us w x (eraseEs arms) of Refl -> Refl
eraseSubstParamsED d ts (EUnpackNested _ p _ arms) =
    let ts1 = ArgTy (TVar Zero) : shiftArgs Zero ts
        xs1 = UVar Zero : shiftUs Zero (eraseArgs ts)
        xs2 = UVar Zero : shiftUs Zero xs1
        xs3 = UVar Zero : shiftUs Zero xs2
     in case eraseSubstParamsED d ts p of
            Refl -> case eraseSubstParamsEsD (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero ts1) arms of
                Refl -> case eraseShiftArgs Zero ts1 of
                    Refl -> case eraseShiftArgs Zero ts of
                        Refl -> case paramsWeakenUs xs3 (shiftUs (Succ Zero) (eraseEs arms)) of
                            Refl -> case paramsWeakenInnerArms xs1 (eraseEs arms) of
                                Refl -> Refl
eraseSubstParamsED d ts (EUnpackCase _ pkg _ arms) = case eraseSubstParamsED d ts pkg of
    Refl -> case eraseSubstParamsEsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) arms of
        Refl -> case eraseShiftArgs Zero ts of
            Refl -> case paramsWeakenUs (UVar Zero : shiftUs Zero (eraseArgs ts)) (eraseEs arms) of
                Refl -> Refl
eraseSubstParamsED d ts (EUnpack _ _ pkg _ body) =
    let ts1 = ArgTy (TVar Zero) : shiftArgs Zero ts
     in case eraseSubstParamsED d ts pkg of
            Refl -> case eraseSubstParamsED (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero ts1) body of
                Refl -> case eraseShiftArgs Zero ts1 of
                    Refl -> case eraseShiftArgs Zero ts of
                        Refl -> case openParamsU (eraseArgs ts) (UOpen (eraseE pkg) (UVar (Succ Zero))) (eraseE body) of
                            Refl -> case paramsOpenU (eraseArgs ts) (UOpen (eraseE pkg) (UVar (Succ Zero))) (eraseE body) of
                                Refl -> Refl
eraseSubstParamsED d ts (EUnpackPack _ _ w e body) =
    let ts1 = ArgTy (TVar Zero) : shiftArgs Zero ts
     in case eraseSubstParamsD d ts w of
            Refl -> case eraseSubstParamsED d ts e of
                Refl -> case eraseSubstParamsED (Succ (Succ d)) (ArgTy (TVar Zero) : shiftArgs Zero ts1) body of
                    Refl -> case eraseShiftArgs Zero ts1 of
                        Refl -> case eraseShiftArgs Zero ts of
                            Refl -> case openParamsU (eraseArgs ts) (eraseTy w) (eraseE body) of
                                Refl -> case paramsOpenU (eraseArgs ts) (eraseTy w) (eraseE body) of
                                    Refl -> Refl
eraseSubstParamsED d ts (ECon _ _ _ ord xs kos es) = case eraseSubstParamsConArgs d ts ord xs kos es of
    Refl -> Refl
eraseSubstParamsED d ts (ECaseMatch e _ m u) = case eraseSubstParamsED d ts e of
    Refl -> case eraseSubstParamsED d ts m of
        Refl -> case eraseSubstParamsED d ts u of
            Refl -> Refl
eraseSubstParamsED d ts (ECaseLit e _ _ alts def) = case eraseSubstParamsED d ts e of
    Refl -> case eraseSubstParamsEsD (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) alts of
        Refl -> case eraseSubstParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) def of
            Refl -> case eraseShiftArgs Zero ts of
                Refl -> Refl
eraseSubstParamsED d ts (ECase _ e _ alts) = case eraseSubstParamsED d ts e of
    Refl -> case eraseSubstParamsEsD d ts alts of
        Refl -> Refl
eraseSubstParamsED d ts (ECaseR _ _ e _ _ alts) = case eraseSubstParamsED d ts e of
    Refl -> case eraseSubstParamsEsD d ts alts of
        Refl -> Refl
eraseSubstParamsED d ts (ELet _ _ a b) = case eraseSubstParamsED d ts a of
    Refl -> case eraseSubstParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
        Refl -> case eraseShiftArgs Zero ts of
            Refl -> Refl
eraseSubstParamsED d ts (EFix _ e) = case eraseSubstParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) e of
    Refl -> case eraseShiftArgs Zero ts of
        Refl -> Refl
eraseSubstParamsED d ts (ETy t) = eraseSubstParamsD d ts t
eraseSubstParamsED _ _ (EAbsurd _ _) = Refl
eraseSubstParamsED d ts (ESizeOrdLam _ b) = case eraseSubstParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
    Refl -> case eraseShiftArgs Zero ts of Refl -> Refl
eraseSubstParamsED d ts (ESizeSubLam _ _ b) = case eraseSubstParamsED (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) b of
    Refl -> case eraseShiftArgs Zero ts of Refl -> Refl
eraseSubstParamsED d ts (ESizeOrdApp f _) = case eraseSubstParamsED d ts f of Refl -> Refl
eraseSubstParamsED d ts (ESizeSubApp f _) = case eraseSubstParamsED d ts f of Refl -> Refl
eraseSubstParamsED d ts (EDelay _ _ _ g) = eraseSubstParamsED d ts g
eraseSubstParamsED d ts (EForce j _ d0) = case eraseSubstParamsED d ts d0 of
    Refl -> case eraseSubstParamsD d ts j of Refl -> Refl
eraseSubstParamsED d ts (ECoerceSize e _) = eraseSubstParamsED d ts e

-- | A direct payload case substitutes the witness in its alternatives.
eraseDemandArms ::
    foreach (w :: Ty) (payload :: U) (arms :: List Expr) ->
    openU (eraseTy w) payload (UCase (UVar Zero) (shiftUs Zero (eraseEs arms)))
        :~: UCase payload (eraseEs (substEs Zero (typeRepl w) arms))
eraseDemandArms w payload arms =
    case eraseSubstEs Zero (RANom (CoRefl unitBody)) (unreflect w) arms of
        Refl -> case eraseUnreflect w of
            Refl -> case shiftSubstUs Zero Zero LEZero (eraseTy w) (eraseEs arms) of
                Refl -> case substShiftUs Zero payload (substUs Zero (eraseTy w) (eraseEs arms)) of
                    Refl -> Refl

-- | Erasing the typed opening substitutes the payload after the witness.
eraseOpenPackBody ::
    foreach (w :: Ty) (payload :: Expr) (body :: Expr) ->
    eraseE (openPackBody w payload body)
        :~: substU Zero (eraseE payload) (substU (Succ Zero) (shiftU Zero (eraseTy w)) (eraseE body))
eraseOpenPackBody w payload body =
    case eraseSubstE Zero (RANom (CoRefl unitBody)) payload (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) body) of
        Refl -> case underE Zero (RANom (CoRefl unitBody)) (unreflect w) body of
            Refl -> case eraseUnreflect w of
                Refl -> Refl

-- | Shift the entries on both sides of an insertion.
shiftInsertU ::
    foreach (c :: Nat) (xs :: List U) (ys :: List U) (v :: U) ->
    Insert xs c v ys -> Insert (shiftUs Zero xs) c (shiftU Zero v) (shiftUs Zero ys)
shiftInsertU Zero _ _ _ InsertHere = InsertHere
shiftInsertU (Succ c) (_ : xs) (_ : ys) v (InsertThere i) = InsertThere (shiftInsertU c xs ys v i)

-- | Inserting an unused parameter preserves the value of a shifted variable.
insertShiftVarU ::
    foreach (c :: Nat) (xs :: List U) (ys :: List U) (x :: Nat) ->
    Insert xs c v ys -> nthU ys (shiftVar c x) :~: nthU xs x
insertShiftVarU Zero _ _ _ InsertHere = Refl
insertShiftVarU (Succ _) (_ : _) (_ : _) Zero (InsertThere _) = Refl
insertShiftVarU (Succ c) (_ : xs) (_ : ys) (Succ x) (InsertThere i) = insertShiftVarU c xs ys x i

-- | Look up the replacement at the removed index and an environment entry elsewhere.
thickEntryU :: U -> List U -> Maybe Nat -> U
thickEntryU v _ Nothing = v
thickEntryU _ xs (Just x) = nthU xs x

-- | Extending the environment shifts each surviving index.
thickEntrySuccU ::
    foreach (v :: U) (y :: U) (xs :: List U) (m :: Maybe Nat) ->
    thickEntryU v (y : xs) (maybeSucc m) :~: thickEntryU v xs m
thickEntrySuccU _ _ _ Nothing = Refl
thickEntrySuccU _ _ _ (Just _) = Refl

-- | Parameter substitution on a variable selects the corresponding entry.
paramsVarU ::
    foreach (xs :: List U) (s :: U) (m :: Maybe Nat) ->
    substParamsU xs (substVarU s m) :~: thickEntryU (substParamsU xs s) xs m
paramsVarU _ _ Nothing = Refl
paramsVarU _ _ (Just _) = Refl

-- | The inserted entry replaces the variable that 'thick' removes.
insertSubstVarU ::
    foreach (c :: Nat) (xs :: List U) (ys :: List U) (v :: U) (x :: Nat) ->
    Insert xs c v ys -> nthU ys x :~: thickEntryU v xs (thick c x)
insertSubstVarU Zero _ _ _ Zero InsertHere = Refl
insertSubstVarU Zero _ _ _ (Succ _) InsertHere = Refl
insertSubstVarU (Succ _) (_ : _) (_ : _) _ Zero (InsertThere _) = Refl
insertSubstVarU (Succ c) (y : xs) (_ : ys) v (Succ x) (InsertThere i) = case insertSubstVarU c xs ys v x i of
    Refl -> case thickEntrySuccU v y xs (thick c x) of
        Refl -> Refl

-- | An inserted parameter supplies the gap in a shifted term.
paramsShiftInsertedU ::
    foreach (c :: Nat) (xs :: List U) (ys :: List U) (v :: U) (b :: U) ->
    Insert xs c v ys -> substParamsU ys (shiftU c b) :~: substParamsU xs b
paramsShiftInsertedU _ _ _ _ (UVisibility _) _ = Refl
paramsShiftInsertedU _ _ _ _ (ULit _) _ = Refl
paramsShiftInsertedU c xs ys _ (UVar x) i = insertShiftVarU c xs ys x i
paramsShiftInsertedU c xs ys v (ULam b) i = case paramsShiftInsertedU (Succ c) (UVar Zero : shiftUs Zero xs) (UVar Zero : shiftUs Zero ys) (shiftU Zero v) b (InsertThere (shiftInsertU c xs ys v i)) of
    Refl -> Refl
paramsShiftInsertedU c xs ys v (UIntAdd _ f a) i = case paramsShiftInsertedU c xs ys v f i of
    Refl -> case paramsShiftInsertedU c xs ys v a i of
        Refl -> Refl
paramsShiftInsertedU c xs ys v (UApp f a) i = case paramsShiftInsertedU c xs ys v f i of
    Refl -> case paramsShiftInsertedU c xs ys v a i of
        Refl -> Refl
paramsShiftInsertedU c xs ys v (UPack f a) i = case paramsShiftInsertedU c xs ys v f i of
    Refl -> case paramsShiftInsertedU c xs ys v a i of
        Refl -> Refl
paramsShiftInsertedU c xs ys v (UOpen e b) i = case paramsShiftInsertedU c xs ys v e i of
    Refl ->
        let xs1 = UVar Zero : shiftUs Zero xs
            ys1 = UVar Zero : shiftUs Zero ys
            v1 = shiftU Zero v
            i1 = InsertThere (shiftInsertU c xs ys v i)
         in case paramsShiftInsertedU (Succ (Succ c)) (UVar Zero : shiftUs Zero xs1) (UVar Zero : shiftUs Zero ys1) (shiftU Zero v1) b (InsertThere (shiftInsertU (Succ c) xs1 ys1 v1 i1)) of
                Refl -> Refl
paramsShiftInsertedU c xs ys v (UCon _ _ as) i = case paramsShiftInsertedUs c xs ys v as i of
    Refl -> Refl
paramsShiftInsertedU c xs ys v (UFam _ as) i = case paramsShiftInsertedUs c xs ys v as i of
    Refl -> Refl
paramsShiftInsertedU c xs ys v (UNode _ _ as) i = case paramsShiftInsertedUs c xs ys v as i of
    Refl -> Refl
paramsShiftInsertedU c xs ys v (UTyApp f a) i = case paramsShiftInsertedU c xs ys v f i of
    Refl -> case paramsShiftInsertedU c xs ys v a i of
        Refl -> Refl
paramsShiftInsertedU c xs ys v (UBind b) i = case paramsShiftInsertedU (Succ c) (UVar Zero : shiftUs Zero xs) (UVar Zero : shiftUs Zero ys) (shiftU Zero v) b (InsertThere (shiftInsertU c xs ys v i)) of
    Refl -> Refl
paramsShiftInsertedU c xs ys v (UNom a) i = case paramsShiftInsertedU c xs ys v a i of
    Refl -> Refl
paramsShiftInsertedU c xs ys v (UCase a as) i = case paramsShiftInsertedU c xs ys v a i of
    Refl -> case paramsShiftInsertedUs c xs ys v as i of
        Refl -> Refl
paramsShiftInsertedU c xs ys v (UCaseLit e _ alts def) i = case paramsShiftInsertedU c xs ys v e i of
    Refl -> case paramsShiftInsertedUs (Succ c) (UVar Zero : shiftUs Zero xs) (UVar Zero : shiftUs Zero ys) (shiftU Zero v) alts (InsertThere (shiftInsertU c xs ys v i)) of
        Refl -> case paramsShiftInsertedU (Succ c) (UVar Zero : shiftUs Zero xs) (UVar Zero : shiftUs Zero ys) (shiftU Zero v) def (InsertThere (shiftInsertU c xs ys v i)) of
            Refl -> Refl
paramsShiftInsertedU c xs ys v (UCaseR a as) i = case paramsShiftInsertedU c xs ys v a i of
    Refl -> case paramsShiftInsertedUs c xs ys v as i of
        Refl -> Refl
paramsShiftInsertedU c xs ys v (UFix b) i = case paramsShiftInsertedU (Succ c) (UVar Zero : shiftUs Zero xs) (UVar Zero : shiftUs Zero ys) (shiftU Zero v) b (InsertThere (shiftInsertU c xs ys v i)) of
    Refl -> Refl

-- | 'paramsShiftInsertedU' on a list.
paramsShiftInsertedUs ::
    foreach (c :: Nat) (xs :: List U) (ys :: List U) (v :: U) (as :: List U) ->
    Insert xs c v ys -> substParamsUs ys (shiftUs c as) :~: substParamsUs xs as
paramsShiftInsertedUs _ _ _ _ [] _ = Refl
paramsShiftInsertedUs c xs ys v (a : as) i = case paramsShiftInsertedU c xs ys v a i of
    Refl -> case paramsShiftInsertedUs c xs ys v as i of
        Refl -> Refl

-- | Parameter substitution commutes with weakening under a fresh binder.
paramsWeakenU ::
    foreach (xs :: List U) (a :: U) ->
    substParamsU (UVar Zero : shiftUs Zero xs) (shiftU Zero a) :~: shiftU Zero (substParamsU xs a)
paramsWeakenU xs a = case paramsShiftInsertedU Zero (shiftUs Zero xs) (UVar Zero : shiftUs Zero xs) (UVar Zero) a InsertHere of
    Refl -> case shiftParamsU Zero xs a of
        Refl -> Refl

-- | Parameter substitution commutes with weakening the alternatives under the payload binder.
paramsWeakenUs ::
    foreach (xs :: List U) (us :: List U) ->
    substParamsUs (UVar Zero : shiftUs Zero xs) (shiftUs Zero us) :~: shiftUs Zero (substParamsUs xs us)
paramsWeakenUs xs us = case paramsShiftInsertedUs Zero (shiftUs Zero xs) (UVar Zero : shiftUs Zero xs) (UVar Zero) us InsertHere of
    Refl -> case shiftParamsUs Zero xs us of
        Refl -> Refl

-- | Insert the outer payload beneath the inner witness during parameter substitution.
paramsWeakenInnerArms ::
    foreach (xs :: List U) (us :: List U) ->
    substParamsUs (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero xs)) (shiftUs (Succ Zero) us)
        :~: shiftUs (Succ Zero) (substParamsUs (UVar Zero : shiftUs Zero xs) us)
paramsWeakenInnerArms xs us =
    let one = Succ Zero
        xs1 = UVar Zero : shiftUs Zero xs
     in case shiftShiftUs (LEZero :: LE Zero Zero) xs of
            Refl -> case paramsShiftInsertedUs one (shiftUs one xs1) (UVar Zero : shiftUs Zero xs1) (UVar one) us (InsertThere InsertHere) of
                Refl -> case shiftParamsUs one xs1 us of Refl -> Refl

-- | An inserted parameter supplies the result of substitution at its index.
paramsSubstInsertedU ::
    foreach (c :: Nat) (xs :: List U) (ys :: List U) (s :: U) (b :: U) ->
    Insert xs c (substParamsU xs s) ys -> substParamsU xs (substU c s b) :~: substParamsU ys b
paramsSubstInsertedU _ _ _ _ (UVisibility _) _ = Refl
paramsSubstInsertedU _ _ _ _ (ULit _) _ = Refl
paramsSubstInsertedU c xs ys s (UVar x) i = case insertSubstVarU c xs ys (substParamsU xs s) x i of
    Refl -> paramsVarU xs s (thick c x)
paramsSubstInsertedU c xs ys s (ULam b) i = case paramsWeakenU xs s of
    Refl -> case paramsSubstInsertedU (Succ c) (UVar Zero : shiftUs Zero xs) (UVar Zero : shiftUs Zero ys) (shiftU Zero s) b (InsertThere (shiftInsertU c xs ys (substParamsU xs s) i)) of
        Refl -> Refl
paramsSubstInsertedU c xs ys s (UIntAdd _ f a) i = case paramsSubstInsertedU c xs ys s f i of
    Refl -> case paramsSubstInsertedU c xs ys s a i of
        Refl -> Refl
paramsSubstInsertedU c xs ys s (UApp f a) i = case paramsSubstInsertedU c xs ys s f i of
    Refl -> case paramsSubstInsertedU c xs ys s a i of
        Refl -> Refl
paramsSubstInsertedU c xs ys s (UPack f a) i = case paramsSubstInsertedU c xs ys s f i of
    Refl -> case paramsSubstInsertedU c xs ys s a i of
        Refl -> Refl
paramsSubstInsertedU c xs ys s (UOpen e b) i = case paramsSubstInsertedU c xs ys s e i of
    Refl -> case paramsWeakenU xs s of
        Refl ->
            let xs1 = UVar Zero : shiftUs Zero xs
                ys1 = UVar Zero : shiftUs Zero ys
                s1 = shiftU Zero s
                i1 = InsertThere (shiftInsertU c xs ys (substParamsU xs s) i)
             in case paramsWeakenU xs1 s1 of
                    Refl -> case paramsSubstInsertedU (Succ (Succ c)) (UVar Zero : shiftUs Zero xs1) (UVar Zero : shiftUs Zero ys1) (shiftU Zero s1) b (InsertThere (shiftInsertU (Succ c) xs1 ys1 (substParamsU xs1 s1) i1)) of
                        Refl -> Refl
paramsSubstInsertedU c xs ys s (UCon _ _ as) i = case paramsSubstInsertedUs c xs ys s as i of
    Refl -> Refl
paramsSubstInsertedU c xs ys s (UFam _ as) i = case paramsSubstInsertedUs c xs ys s as i of
    Refl -> Refl
paramsSubstInsertedU c xs ys s (UNode _ _ as) i = case paramsSubstInsertedUs c xs ys s as i of
    Refl -> Refl
paramsSubstInsertedU c xs ys s (UTyApp f a) i = case paramsSubstInsertedU c xs ys s f i of
    Refl -> case paramsSubstInsertedU c xs ys s a i of
        Refl -> Refl
paramsSubstInsertedU c xs ys s (UBind b) i = case paramsWeakenU xs s of
    Refl -> case paramsSubstInsertedU (Succ c) (UVar Zero : shiftUs Zero xs) (UVar Zero : shiftUs Zero ys) (shiftU Zero s) b (InsertThere (shiftInsertU c xs ys (substParamsU xs s) i)) of
        Refl -> Refl
paramsSubstInsertedU c xs ys s (UNom a) i = case paramsSubstInsertedU c xs ys s a i of
    Refl -> Refl
paramsSubstInsertedU c xs ys s (UCase a as) i = case paramsSubstInsertedU c xs ys s a i of
    Refl -> case paramsSubstInsertedUs c xs ys s as i of
        Refl -> Refl
paramsSubstInsertedU c xs ys s (UCaseLit e _ alts def) i = case paramsSubstInsertedU c xs ys s e i of
    Refl -> case paramsWeakenU xs s of
        Refl -> case paramsSubstInsertedUs (Succ c) (UVar Zero : shiftUs Zero xs) (UVar Zero : shiftUs Zero ys) (shiftU Zero s) alts (InsertThere (shiftInsertU c xs ys (substParamsU xs s) i)) of
            Refl -> case paramsSubstInsertedU (Succ c) (UVar Zero : shiftUs Zero xs) (UVar Zero : shiftUs Zero ys) (shiftU Zero s) def (InsertThere (shiftInsertU c xs ys (substParamsU xs s) i)) of
                Refl -> Refl
paramsSubstInsertedU c xs ys s (UCaseR a as) i = case paramsSubstInsertedU c xs ys s a i of
    Refl -> case paramsSubstInsertedUs c xs ys s as i of
        Refl -> Refl
paramsSubstInsertedU c xs ys s (UFix b) i = case paramsWeakenU xs s of
    Refl -> case paramsSubstInsertedU (Succ c) (UVar Zero : shiftUs Zero xs) (UVar Zero : shiftUs Zero ys) (shiftU Zero s) b (InsertThere (shiftInsertU c xs ys (substParamsU xs s) i)) of
        Refl -> Refl

-- | 'paramsSubstInsertedU' on a list.
paramsSubstInsertedUs ::
    foreach (c :: Nat) (xs :: List U) (ys :: List U) (s :: U) (as :: List U) ->
    Insert xs c (substParamsU xs s) ys -> substParamsUs xs (substUs c s as) :~: substParamsUs ys as
paramsSubstInsertedUs _ _ _ _ [] _ = Refl
paramsSubstInsertedUs c xs ys s (a : as) i = case paramsSubstInsertedU c xs ys s a i of
    Refl -> case paramsSubstInsertedUs c xs ys s as i of
        Refl -> Refl

-- | Opening after parameter substitution supplies the witness at index one.
openParamsU ::
    foreach (xs :: List U) (w :: U) (b :: U) ->
    substU
        (Succ Zero)
        (shiftU Zero (substParamsU xs w))
        (substParamsU (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero xs)) b)
        :~: substParamsU (UVar Zero : shiftU Zero (substParamsU xs w) : shiftUs Zero xs) b
openParamsU xs w b =
    let w' = substParamsU xs w
     in case substSubstParamsU (Succ Zero) (shiftU Zero w') (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero xs)) b of
            Refl -> case shiftSubstUs Zero Zero LEZero w' (shiftUs Zero xs) of
                Refl -> case substShiftUs Zero w' xs of
                    Refl -> Refl

-- | Parameter substitution after opening supplies the same witness at index one.
paramsOpenU ::
    foreach (xs :: List U) (w :: U) (b :: U) ->
    substParamsU (UVar Zero : shiftUs Zero xs) (substU (Succ Zero) (shiftU Zero w) b)
        :~: substParamsU (UVar Zero : shiftU Zero (substParamsU xs w) : shiftUs Zero xs) b
paramsOpenU xs w b = case paramsWeakenU xs w of
    Refl ->
        paramsSubstInsertedU
            (Succ Zero)
            (UVar Zero : shiftUs Zero xs)
            (UVar Zero : shiftU Zero (substParamsU xs w) : shiftUs Zero xs)
            (shiftU Zero w)
            b
            (InsertThere InsertHere)

-- | 'eraseSubstParamsED' on a list of expressions.
eraseSubstParamsEsD ::
    foreach (d :: Nat) (ts :: List Arg) (es :: List Expr) ->
    eraseEs (substParamsEsD d ts es) :~: substParamsUs (eraseArgs ts) (eraseEs es)
eraseSubstParamsEsD _ _ [] = Refl
eraseSubstParamsEsD d ts (e : es) = case eraseSubstParamsED d ts e of
    Refl -> case eraseSubstParamsEsD d ts es of
        Refl -> Refl

-- | 'eraseSubstParamsD' on constructor arguments in telescope order.
eraseSubstParamsConArgs ::
    foreach (d :: Nat) (ts :: List Arg) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    conArgsUOrd ord (substParamsListD d ts xs) (substParamsRArgsD d ts kos) (substParamsEsD d ts es)
        :~: substParamsUs (eraseArgs ts) (conArgsUOrd ord xs kos es)
eraseSubstParamsConArgs _ _ [] _ _ _ = Refl
eraseSubstParamsConArgs d ts (TagTy : ord) (x : xs) kos es = case eraseSubstParamsD d ts x of
    Refl -> case eraseSubstParamsConArgs d ts ord xs kos es of
        Refl -> Refl
eraseSubstParamsConArgs _ _ (TagTy : _) [] _ _ = Refl
eraseSubstParamsConArgs d ts (TagTyK : ord) (x : xs) kos es = case eraseSubstParamsD d ts x of
    Refl -> case eraseSubstParamsConArgs d ts ord xs kos es of
        Refl -> Refl
eraseSubstParamsConArgs _ _ (TagTyK : _) [] _ _ = Refl
eraseSubstParamsConArgs d ts (TagTyArr : ord) (x : xs) kos es = case eraseSubstParamsD d ts x of
    Refl -> case eraseSubstParamsConArgs d ts ord xs kos es of
        Refl -> Refl
eraseSubstParamsConArgs _ _ (TagTyArr : _) [] _ _ = Refl
eraseSubstParamsConArgs d ts (TagCo : ord) xs (_ : kos) es = case eraseSubstParamsConArgs d ts ord xs kos es of
    Refl -> Refl
eraseSubstParamsConArgs _ _ (TagCo : _) _ [] _ = Refl
eraseSubstParamsConArgs d ts (TagTm : ord) xs kos (e : es) = case eraseSubstParamsED d ts e of
    Refl -> case eraseSubstParamsConArgs d ts ord xs kos es of
        Refl -> Refl
eraseSubstParamsConArgs d ts (TagPrim : ord) xs kos (e : es) = case eraseSubstParamsED d ts e of
    Refl -> case eraseSubstParamsConArgs d ts ord xs kos es of
        Refl -> case paramsWeakenU (eraseArgs ts) (eraseE e) of Refl -> Refl
eraseSubstParamsConArgs _ _ (TagTm : _) _ _ [] = Refl
eraseSubstParamsConArgs _ _ (TagPrim : _) _ _ [] = Refl

-- | Erasure commutes with 'substParamsKind'.
eraseSubstParamsKind ::
    foreach (ts :: List Ty) (k :: Kind) ->
    eraseKind (substParamsKind ts k) :~: substParamsU (eraseTys ts) (eraseKind k)
eraseSubstParamsKind ts k = case eraseSubstParamsKindD Zero (tyArgs ts) k of
    Refl -> case eraseTyArgs ts of
        Refl -> Refl

-- | Erasure commutes with 'substParams'.
eraseSubstParams ::
    foreach (ts :: List Ty) (t :: Ty) ->
    eraseTy (substParams ts t) :~: substParamsU (eraseTys ts) (eraseTy t)
eraseSubstParams ts t = case eraseSubstParamsD Zero (tyArgs ts) t of
    Refl -> case eraseTyArgs ts of
        Refl -> Refl

-- | 'eraseSubstParams' on a list of types.
eraseSubstParamsList ::
    foreach (ts :: List Ty) (us :: List Ty) ->
    eraseTys (substParamsList ts us) :~: substParamsUs (eraseTys ts) (eraseTys us)
eraseSubstParamsList ts us = case eraseSubstParamsListD Zero (tyArgs ts) us of
    Refl -> case eraseTyArgs ts of
        Refl -> Refl

-- | Erasure of 'instTy' matches 'substU'.
eraseInstTy ::
    foreach (b :: Ty) (t :: Ty) ->
    eraseTy (instTy b t) :~: substU Zero (eraseTy t) (eraseTy b)
eraseInstTy b t = case eraseSubstTy Zero (RANom (CoRefl unitBody)) (unreflect t) b of
    Refl -> case eraseUnreflect t of
        Refl -> Refl

-- | Erasure of 'instKind' matches 'substU'.
eraseInstKind ::
    foreach (k :: Kind) (t :: Ty) ->
    eraseKind (instKind k t) :~: substU Zero (eraseTy t) (eraseKind k)
eraseInstKind k t = case eraseSubstKind Zero (RANom (CoRefl unitBody)) (unreflect t) k of
    Refl -> case eraseUnreflect t of
        Refl -> Refl

-- | Erasure of 'instKindCo' matches 'substU' with bullet.
eraseInstKindCo ::
    foreach (k :: Kind) (co :: Co) ->
    eraseKind (instKindCo k co) :~: substU Zero uBullet (eraseKind k)
eraseInstKindCo k co = eraseSubstKind Zero (RANom co) (ETy unitBody) k

-- | Every kind-cast variable erases to @UVar Zero@.
eraseCastKindVar :: foreach (k :: Kind) (kco :: KCo) -> eraseTy (castKindVar k kco) :~: UVar Zero
eraseCastKindVar KType _ = Refl
eraseCastKindVar (KUnboxed _) _ = Refl
eraseCastKindVar (KTy _) _ = Refl
eraseCastKindVar (KFun _ _ _) _ = Refl
eraseCastKindVar (KCoFun _ _ _) _ = Refl

-- | Erasure of 'instTm' matches 'substU'.
eraseInstTm ::
    foreach (b :: Ty) (e :: Expr) ->
    eraseTy (instTm b e) :~: substU Zero (eraseE e) (eraseTy b)
eraseInstTm b e = eraseSubstTy Zero (RANom (CoRefl unitBody)) e b

-- | Erasure of 'instCo' matches 'substU' with bullet.
eraseInstCo ::
    foreach (b :: Ty) (co :: Co) ->
    eraseTy (instCo b co) :~: substU Zero uBullet (eraseTy b)
eraseInstCo b co = eraseSubstTy Zero (RANom co) (ETy unitBody) b

eraseInstRCo ::
    foreach (b :: Ty) (co :: RCo) ->
    eraseTy (instRCo b co) :~: substU Zero uBullet (eraseTy b)
eraseInstRCo b co = eraseSubstTy Zero (RARep co) (ETy unitBody) b

-- | Erasure of 'instTyE' matches 'substU'.
eraseInstTyE ::
    foreach (b :: Expr) (t :: Ty) ->
    eraseE (instTyE b t) :~: substU Zero (eraseTy t) (eraseE b)
eraseInstTyE b t = case eraseSubstE Zero (RANom (CoRefl unitBody)) (unreflect t) b of
    Refl -> case eraseUnreflect t of
        Refl -> Refl

-- | Erasure of 'instTmE' matches 'substU'.
eraseInstTmE ::
    foreach (b :: Expr) (e :: Expr) ->
    eraseE (instTmE b e) :~: substU Zero (eraseE e) (eraseE b)
eraseInstTmE b e = eraseSubstE Zero (RANom (CoRefl unitBody)) e b

-- | Erasure of 'instCoE' matches 'substU' with bullet.
eraseInstCoE ::
    foreach (b :: Expr) (co :: Co) ->
    eraseE (instCoE b co) :~: substU Zero uBullet (eraseE b)
eraseInstCoE b co = eraseSubstE Zero (RANom co) (ETy unitBody) b

-- | Erasure of size-ordering substitution into an expression matches 'substU' with bullet.
eraseInstSizeOrdE ::
    foreach (b :: Expr) (ev :: SizeOrdEv) ->
    eraseE (substE Zero (sizeOrdRepl ev) b) :~: substU Zero uBullet (eraseE b)
eraseInstSizeOrdE b ev = eraseSubstE Zero (RASizeOrd ev) (ETy unitBody) b

-- | Erasure of size-subtyping substitution into an expression matches 'substU' with bullet.
eraseInstSizeSubE ::
    foreach (b :: Expr) (sc :: SizeSubEv) ->
    eraseE (substE Zero (sizeSubRepl sc) b) :~: substU Zero uBullet (eraseE b)
eraseInstSizeSubE b sc = eraseSubstE Zero (RASizeSub sc) (ETy unitBody) b

-- | Erasure commutes with curried type application to a list of arguments.
eraseApplyTyArgs ::
    foreach (f :: Ty) (ts :: List Ty) ->
    eraseTy (applyTyArgs f ts) :~: applyTyU (eraseTy f) (eraseTys ts)
eraseApplyTyArgs _ [] = Refl
eraseApplyTyArgs f (t : ts) = eraseApplyTyArgs (TApp f t) ts

-- | Erasure of a type-constructor application matches 'uConApp'.
eraseTConApp ::
    foreach (d :: Nat) (ts :: List Ty) ->
    eraseTy (tConApp d ts) :~: uConApp d (eraseTys ts)
eraseTConApp d ts = eraseApplyTyArgs (TCon d) ts

-- | The erasure of an application to expressions.
eraseApplyArgs :: foreach (f :: Expr) (es :: List Expr) -> eraseE (applyArgs f es) :~: applyU (eraseE f) (eraseEs es)
eraseApplyArgs _ [] = Refl
eraseApplyArgs f (e : es) = eraseApplyArgs (EApp f e) es

-- | The erasure of the tagged application of an alternative.
eraseApplyOrd ::
    foreach (ord :: List SlotTag) (f :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    eraseE (applyOrd ord f xs kos es) :~: applyU (eraseE f) (conArgsUOrd ord xs kos es)
eraseApplyOrd [] _ _ _ _ = Refl
eraseApplyOrd (TagTy : ord) f (x : xs) kos es = eraseApplyOrd ord (ETApp f x) xs kos es
eraseApplyOrd (TagTy : _) _ [] _ _ = Refl
eraseApplyOrd (TagTyK : ord) f (x : xs) kos es = eraseApplyOrd ord (ETApp f x) xs kos es
eraseApplyOrd (TagTyK : _) _ [] _ _ = Refl
eraseApplyOrd (TagTyArr : ord) f (x : xs) kos es = eraseApplyOrd ord (ETApp f x) xs kos es
eraseApplyOrd (TagTyArr : _) _ [] _ _ = Refl
eraseApplyOrd (TagCo : ord) f xs (RANom k : kos) es = eraseApplyOrd ord (ECoApp f k) xs kos es
eraseApplyOrd (TagCo : ord) f xs (RARep k : kos) es = eraseApplyOrd ord (ECoAppR f k) xs kos es
eraseApplyOrd (TagCo : ord) f xs (RAPhant t _ : kos) es = eraseApplyOrd ord (ECoAppR f (RCoRefl t)) xs kos es
eraseApplyOrd (TagCo : ord) f xs (RASizeOrd ev : kos) es = eraseApplyOrd ord (ESizeOrdApp f ev) xs kos es
eraseApplyOrd (TagCo : ord) f xs (RASizeSub sc : kos) es = eraseApplyOrd ord (ESizeSubApp f sc) xs kos es
eraseApplyOrd (TagCo : _) _ _ [] _ = Refl
eraseApplyOrd (TagTm : ord) f xs kos (e : es) = eraseApplyOrd ord (EApp f e) xs kos es
eraseApplyOrd (TagPrim : ord) f xs kos (e : es) = case eraseShiftE Zero e of Refl -> eraseApplyOrd ord (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es
eraseApplyOrd (TagTm : _) _ _ _ [] = Refl
eraseApplyOrd (TagPrim : _) _ _ _ [] = Refl

-- | Erasure keeps the explicit or default branch selected by a literal.
eraseBranchAt ::
    foreach (i :: Maybe Nat) (as :: List Expr) (def :: Expr) ->
    eraseE (branchAt i as def) :~: branchAt i (eraseEs as) (eraseE def)
eraseBranchAt Nothing _ _ = Refl
eraseBranchAt (Just _) [] _ = Refl
eraseBranchAt (Just Zero) (_ : _) _ = Refl
eraseBranchAt (Just (Succ i)) (_ : as) def = eraseBranchAt (Just i) as def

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

-- | The representationally pushed existentials at no existentials are no existentials.
pushXsOrdRNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (k :: Nat) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushXsOrdR ord j rco [] k xs0 kos0 es0 :~: []
pushXsOrdRNil [] _ _ _ _ _ _ = Refl
pushXsOrdRNil (TagTy : ord) j rco k xs0 kos0 es0 = pushXsOrdRNil ord j rco k xs0 kos0 es0
pushXsOrdRNil (TagTyK : ord) j rco k xs0 kos0 es0 = pushXsOrdRNil ord j rco (Succ k) xs0 kos0 es0
pushXsOrdRNil (TagTyArr : ord) j rco k xs0 kos0 es0 = pushXsOrdRNil ord j rco (Succ k) xs0 kos0 es0
pushXsOrdRNil (TagCo : ord) j rco k xs0 kos0 es0 = pushXsOrdRNil ord j rco (Succ (Succ k)) xs0 kos0 es0
pushXsOrdRNil (TagTm : ord) j rco k xs0 kos0 es0 = pushXsOrdRNil ord j rco (Succ k) xs0 kos0 es0
pushXsOrdRNil (TagPrim : ord) j rco k xs0 kos0 es0 = pushXsOrdRNil ord j rco (Succ k) xs0 kos0 es0

-- | The representationally pushed coercions at no coercions are no coercions.
pushKosOrdRNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushKosOrdR ord j rco xs k [] es kos0 es0 :~: []
pushKosOrdRNil [] _ _ _ _ _ _ _ = Refl
pushKosOrdRNil (TagTy : ord) j rco xs k es kos0 es0 = pushKosOrdRNil ord j rco xs k es kos0 es0
pushKosOrdRNil (TagTyK : ord) j rco xs k es kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) es kos0 es0
pushKosOrdRNil (TagTyArr : ord) j rco xs k es kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) es kos0 es0
pushKosOrdRNil (TagCo : ord) j rco xs k es kos0 es0 = pushKosOrdRNil ord j rco xs (Succ (Succ k)) es kos0 es0
pushKosOrdRNil (TagTm : ord) j rco xs k (_ : es) kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) es kos0 es0
pushKosOrdRNil (TagPrim : ord) j rco xs k (_ : es) kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) es kos0 es0
pushKosOrdRNil (TagTm : ord) j rco xs k [] kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) [] kos0 es0
pushKosOrdRNil (TagPrim : ord) j rco xs k [] kos0 es0 = pushKosOrdRNil ord j rco xs (Succ k) [] kos0 es0

-- | The representationally pushed fields at no fields are no fields.
pushEsOrdRNil ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushEsOrdR ord j rco xs k kos [] kos0 es0 :~: []
pushEsOrdRNil [] _ _ _ _ _ _ _ = Refl
pushEsOrdRNil (TagTy : ord) j rco xs k kos kos0 es0 = pushEsOrdRNil ord j rco xs k kos kos0 es0
pushEsOrdRNil (TagTyK : ord) j rco xs k kos kos0 es0 = pushEsOrdRNil ord j rco xs (Succ k) kos kos0 es0
pushEsOrdRNil (TagTyArr : ord) j rco xs k kos kos0 es0 = pushEsOrdRNil ord j rco xs (Succ k) kos kos0 es0
pushEsOrdRNil (TagCo : ord) j rco xs k (_ : kos) kos0 es0 = pushEsOrdRNil ord j rco xs (Succ (Succ k)) kos kos0 es0
pushEsOrdRNil (TagCo : ord) j rco xs k [] kos0 es0 = pushEsOrdRNil ord j rco xs (Succ (Succ k)) [] kos0 es0
pushEsOrdRNil (TagTm : ord) j rco xs k kos kos0 es0 = pushEsOrdRNil ord j rco xs (Succ k) kos kos0 es0
pushEsOrdRNil (TagPrim : ord) j rco xs k kos kos0 es0 = pushEsOrdRNil ord j rco xs (Succ k) kos kos0 es0

-- | Reverse @us@ onto accumulator @acc@.
revAppendUs :: List U -> List U -> List U
revAppendUs [] acc = acc
revAppendUs (u : us) acc = revAppendUs us (u : acc)

-- | Reverse a list of erased terms.
revUs :: List U -> List U
revUs us = revAppendUs us []

-- | Erasure commutes with 'revAppendTys'.
eraseRevAppendTys ::
    foreach (ts :: List Ty) (acc :: List Ty) ->
    eraseTys (revAppendTys ts acc) :~: revAppendUs (eraseTys ts) (eraseTys acc)
eraseRevAppendTys [] _ = Refl
eraseRevAppendTys (t : ts) acc = eraseRevAppendTys ts (t : acc)

-- | Erasure commutes with 'revTys'.
eraseRevTys :: foreach (ts :: List Ty) -> eraseTys (revTys ts) :~: revUs (eraseTys ts)
eraseRevTys ts = eraseRevAppendTys ts []

-- | Substituting @UVar c@ at position @c@ into a variable shifted at @Succ c@ is the identity.
substSelfShiftVar ::
    foreach (c :: Nat) (x :: Nat) ->
    substVarU (UVar c) (thick c (shiftVar (Succ c) x)) :~: UVar x
substSelfShiftVar Zero Zero = Refl
substSelfShiftVar Zero (Succ _) = Refl
substSelfShiftVar (Succ _) Zero = Refl
substSelfShiftVar (Succ c) (Succ x) = case substSelfShiftVar c x of
    Refl -> case thick c (shiftVar (Succ c) x) of
        Nothing -> Refl
        Just _ -> Refl

-- | Substituting @UVar c@ at position @c@ into a term shifted at @Succ c@ is the identity.
substSelfShiftU ::
    foreach (c :: Nat) (u :: U) ->
    substU c (UVar c) (shiftU (Succ c) u) :~: u
substSelfShiftU _ (UVisibility _) = Refl
substSelfShiftU _ (ULit _) = Refl
substSelfShiftU c (UVar x) = substSelfShiftVar c x
substSelfShiftU c (ULam b) = case substSelfShiftU (Succ c) b of
    Refl -> Refl
substSelfShiftU c (UIntAdd _ f a) = case substSelfShiftU c f of
    Refl -> case substSelfShiftU c a of
        Refl -> Refl
substSelfShiftU c (UApp f a) = case substSelfShiftU c f of
    Refl -> case substSelfShiftU c a of
        Refl -> Refl
substSelfShiftU c (UPack f a) = case substSelfShiftU c f of
    Refl -> case substSelfShiftU c a of
        Refl -> Refl
substSelfShiftU c (UOpen e b) = case substSelfShiftU c e of
    Refl -> case substSelfShiftU (Succ (Succ c)) b of
        Refl -> Refl
substSelfShiftU c (UCon d i us) = case substSelfShiftUs c us of
    Refl -> Refl
substSelfShiftU c (UFam _ us) = case substSelfShiftUs c us of
    Refl -> Refl
substSelfShiftU c (UNode tg d us) = case substSelfShiftUs c us of
    Refl -> Refl
substSelfShiftU c (UTyApp f a) = case substSelfShiftU c f of
    Refl -> case substSelfShiftU c a of
        Refl -> Refl
substSelfShiftU c (UBind b) = case substSelfShiftU (Succ c) b of
    Refl -> Refl
substSelfShiftU c (UNom u) = case substSelfShiftU c u of
    Refl -> Refl
substSelfShiftU c (UCase e alts) = case substSelfShiftU c e of
    Refl -> case substSelfShiftUs c alts of
        Refl -> Refl
substSelfShiftU c (UCaseLit e _ alts def) = case substSelfShiftU c e of
    Refl -> case substSelfShiftUs (Succ c) alts of
        Refl -> case substSelfShiftU (Succ c) def of
            Refl -> Refl
substSelfShiftU c (UCaseR e alts) = case substSelfShiftU c e of
    Refl -> case substSelfShiftUs c alts of
        Refl -> Refl
substSelfShiftU c (UFix b) = case substSelfShiftU (Succ c) b of
    Refl -> Refl

-- | 'substSelfShiftU' on a list of erased terms.
substSelfShiftUs ::
    foreach (c :: Nat) (us :: List U) ->
    substUs c (UVar c) (shiftUs (Succ c) us) :~: us
substSelfShiftUs _ [] = Refl
substSelfShiftUs c (u : us) = case substSelfShiftU c u of
    Refl -> case substSelfShiftUs c us of
        Refl -> Refl

-- | Substituting the kind-cast bound variable into a shifted body keeps its erasure.
eraseAdjustAllBodyStep ::
    foreach (k :: Kind) (kco :: KCo) (b :: Ty) ->
    eraseTy (instTy (shiftTy (Succ Zero) b) (castKindVar k kco)) :~: eraseTy b
eraseAdjustAllBodyStep k kco b =
    case eraseInstTy (shiftTy (Succ Zero) b) (castKindVar k kco) of
        Refl -> case eraseCastKindVar k kco of
            Refl -> case eraseShiftTy (Succ Zero) b of
                Refl -> substSelfShiftU Zero (eraseTy b)

-- | Adjusting a universal body keeps its consistency erasure.
eraseAdjustAllBody ::
    foreach (k :: Kind) (kco :: KCo) (b :: Ty) ->
    eraseTy (adjustAllBody k kco b) :~: eraseTy b
eraseAdjustAllBody _ (KCoRefl _) _ = Refl
eraseAdjustAllBody k kco@(KCoSym _) b = eraseAdjustAllBodyStep k kco b
eraseAdjustAllBody k kco@(KCoTrans _ _) b = eraseAdjustAllBodyStep k kco b
eraseAdjustAllBody k kco@(KCoTy _) b = eraseAdjustAllBodyStep k kco b
eraseAdjustAllBody k kco@(KCoFunK _ _ _) b = eraseAdjustAllBodyStep k kco b
eraseAdjustAllBody k kco@(KCoCoFun _ _ _) b = eraseAdjustAllBodyStep k kco b
eraseAdjustAllBody k kco@(KCoAllDom _) b = eraseAdjustAllBodyStep k kco b

eraseAdjustFunKindStep ::
    foreach (k :: Kind) (kco :: KCo) (kb :: Kind) ->
    eraseKind (instKind (shiftKind (Succ Zero) kb) (castKindVar k kco)) :~: eraseKind kb
eraseAdjustFunKindStep k kco kb =
    case eraseInstKind (shiftKind (Succ Zero) kb) (castKindVar k kco) of
        Refl -> case eraseCastKindVar k kco of
            Refl -> case eraseShiftKind (Succ Zero) kb of
                Refl -> substSelfShiftU Zero (eraseKind kb)

-- | Adjusting a function-kind codomain keeps its consistency erasure.
eraseAdjustFunKind ::
    foreach (k :: Kind) (kco :: KCo) (kb :: Kind) ->
    eraseKind (adjustFunBody k kco kb) :~: eraseKind kb
eraseAdjustFunKind _ (KCoRefl _) _ = Refl
eraseAdjustFunKind k kco@(KCoSym _) kb = eraseAdjustFunKindStep k kco kb
eraseAdjustFunKind k kco@(KCoTrans _ _) kb = eraseAdjustFunKindStep k kco kb
eraseAdjustFunKind k kco@(KCoTy _) kb = eraseAdjustFunKindStep k kco kb
eraseAdjustFunKind k kco@(KCoFunK _ _ _) kb = eraseAdjustFunKindStep k kco kb
eraseAdjustFunKind k kco@(KCoCoFun _ _ _) kb = eraseAdjustFunKindStep k kco kb
eraseAdjustFunKind k kco@(KCoAllDom _) kb = eraseAdjustFunKindStep k kco kb

-- | Adjusting a term body under a term binder keeps its consistency erasure.
eraseAdjustLamBody ::
    foreach (ca :: Co) (e :: Expr) ->
    eraseE (adjustLamBody ca e) :~: eraseE e
eraseAdjustLamBody ca e =
    case eraseInstTmE (shiftE (Succ Zero) e) (ECast (EVar Zero) (CoSym (shiftCo Zero ca))) of
        Refl -> case eraseShiftE (Succ Zero) e of
            Refl -> substSelfShiftU Zero (eraseE e)

eraseAdjustTLamBodyStep ::
    foreach (k :: Kind) (kco :: KCo) (e :: Expr) ->
    eraseE (instTyE (shiftE (Succ Zero) e) (castKindVar k kco)) :~: eraseE e
eraseAdjustTLamBodyStep k kco e =
    case eraseInstTyE (shiftE (Succ Zero) e) (castKindVar k kco) of
        Refl -> case eraseCastKindVar k kco of
            Refl -> case eraseShiftE (Succ Zero) e of
                Refl -> substSelfShiftU Zero (eraseE e)

-- | Adjusting a term body under a type binder keeps its consistency erasure.
eraseAdjustTLamBody ::
    foreach (k :: Kind) (kco :: KCo) (e :: Expr) ->
    eraseE (adjustTLamBody k kco e) :~: eraseE e
eraseAdjustTLamBody _ (KCoRefl _) _ = Refl
eraseAdjustTLamBody k kco@(KCoSym _) e = eraseAdjustTLamBodyStep k kco e
eraseAdjustTLamBody k kco@(KCoTrans _ _) e = eraseAdjustTLamBodyStep k kco e
eraseAdjustTLamBody k kco@(KCoTy _) e = eraseAdjustTLamBodyStep k kco e
eraseAdjustTLamBody k kco@(KCoFunK _ _ _) e = eraseAdjustTLamBodyStep k kco e
eraseAdjustTLamBody k kco@(KCoCoFun _ _ _) e = eraseAdjustTLamBodyStep k kco e
eraseAdjustTLamBody k kco@(KCoAllDom _) e = eraseAdjustTLamBodyStep k kco e

-- | Adjusting a recursive fixpoint body keeps its consistency erasure.
eraseAdjustFixBody ::
    foreach (ca :: Co) (e :: Expr) ->
    eraseE (adjustFixBody ca e) :~: eraseE e
eraseAdjustFixBody ca e = eraseAdjustLamBody ca e

-- | The target witness has the same consistency erasure for every binder kind.
erasedPackWitness :: foreach (k :: Kind) (w :: Ty) (co :: RCo) -> eraseTy w :~: eraseTy (adjustPackWitness k w co)
erasedPackWitness KType _ _ = Refl
erasedPackWitness (KUnboxed _) _ _ = Refl
erasedPackWitness (KTy _) w _ = case eraseUnreflect w of Refl -> Refl
erasedPackWitness (KFun _ _ _) _ _ = Refl
erasedPackWitness (KCoFun _ _ _) _ _ = Refl

-- | Opening the outer package instantiates its witness below the remaining witness binder.
outerDemandBeta ::
    foreach (w :: U) (x :: U) (arms :: List U) ->
    openU w x (UOpen (UVar Zero) (UCase (UVar Zero) (shiftUs Zero (shiftUs (Succ Zero) arms))))
        :~: UOpen x (UCase (UVar Zero) (shiftUs Zero (substUs (Succ Zero) (shiftU Zero w) arms)))
outerDemandBeta w x arms =
    let one = Succ Zero
        two = Succ one
        w1 = shiftU Zero w
        w2 = shiftU Zero w1
        rest = substUs one w1 arms
     in case shiftSubstUs Zero two LEZero w2 (shiftUs one arms) of
            Refl -> case shiftShiftU (LEZero :: LE Zero Zero) w of
                Refl -> case shiftSubstUs one one (LESucc LEZero) w1 arms of
                    Refl -> case shiftSubstUs Zero one LEZero (shiftU Zero x) (shiftUs one rest) of
                        Refl -> case substShiftUs one (shiftU Zero x) rest of
                            Refl -> Refl

-- | A single nominal package beta leaves the inner lexical case.
eraseOuterDemand ::
    foreach (w :: Ty) (x :: U) (arms :: List Expr) ->
    openU (eraseTy w) x (UOpen (UVar Zero) (UCase (UVar Zero) (shiftUs Zero (shiftUs (Succ Zero) (eraseEs arms)))))
        :~: UOpen x (UCase (UVar Zero) (shiftUs Zero (eraseEs (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))))
eraseOuterDemand w x arms =
    case shiftCohEvidence Zero (RANom (CoRefl unitBody)) (unreflect w) of
        Refl -> case eraseSubstEs (Succ Zero) (shiftRArg Zero (RANom (CoRefl unitBody))) (shiftE Zero (unreflect w)) arms of
            Refl -> case eraseShiftE Zero (unreflect w) of
                Refl -> case eraseUnreflect w of Refl -> outerDemandBeta (eraseTy w) x (eraseEs arms)

-- | Commute a free substitution past the two removed payload positions.
substNestedShifts ::
    foreach (c :: Nat) (x :: U) (us :: List U) ->
    substUs (Succ (Succ (Succ (Succ c)))) (shiftU Zero (shiftU Zero (shiftU Zero (shiftU Zero x)))) (shiftUs Zero (shiftUs (Succ Zero) us))
        :~: shiftUs Zero (shiftUs (Succ Zero) (substUs (Succ (Succ c)) (shiftU Zero (shiftU Zero x)) us))
substNestedShifts c x us =
    case shiftSubstUs Zero (Succ (Succ (Succ c))) LEZero (shiftU Zero (shiftU Zero (shiftU Zero x))) (shiftUs (Succ Zero) us) of
        Refl -> case shiftShiftU (LEZero :: LE Zero Zero) (shiftU Zero x) of
            Refl -> case shiftSubstUs (Succ Zero) (Succ (Succ c)) (LESucc LEZero) (shiftU Zero (shiftU Zero x)) us of
                Refl -> Refl

-- | Insertion traverses both bound positions.
shiftOpenUs ::
    foreach (c :: Nat) (w :: U) (x :: U) (arms :: List U) ->
    shiftUs c (substUs Zero x (substUs (Succ Zero) (shiftU Zero w) arms)) :~: substUs Zero (shiftU c x) (substUs (Succ Zero) (shiftU Zero (shiftU c w)) (shiftUs (Succ (Succ c)) arms))
shiftOpenUs c w x arms =
    case shiftInstUs Zero c LEZero x (substUs (Succ Zero) (shiftU Zero w) arms) of
        Refl -> case shiftInstUs (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero w) arms of
            Refl -> case shiftShiftU (LEZero :: LE Zero c) w of Refl -> Refl

-- | Substitution traverses both bound positions.
substOpenUs ::
    foreach (c :: Nat) (s :: U) (w :: U) (x :: U) (arms :: List U) ->
    substUs c s (substUs Zero x (substUs (Succ Zero) (shiftU Zero w) arms)) :~: substUs Zero (substU c s x) (substUs (Succ Zero) (shiftU Zero (substU c s w)) (substUs (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) arms))
substOpenUs c s w x arms =
    case substSubstUs Zero c LEZero s x (substUs (Succ Zero) (shiftU Zero w) arms) of
        Refl -> case substSubstUs (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero s) (shiftU Zero w) arms of
            Refl -> case shiftSubstU Zero c LEZero s w of
                Refl -> case shiftShiftU (LEZero :: LE Zero Zero) s of Refl -> Refl

-- | A pair of actual arguments occupies the two private binder slots.
paramsObservedArms ::
    foreach (xs :: List U) (w :: U) (x :: U) (arms :: List U) ->
    substParamsUs xs (substUs Zero x (substUs (Succ Zero) (shiftU Zero w) arms))
        :~: substParamsUs (substParamsU xs x : substParamsU xs w : xs) arms
paramsObservedArms xs w x arms =
    let x2 = substParamsU xs x
        w2 = substParamsU xs w
     in case paramsSubstInsertedUs Zero xs (x2 : xs) x (substUs (Succ Zero) (shiftU Zero w) arms) InsertHere of
            Refl -> case paramsShiftInsertedU Zero xs (x2 : xs) x2 w InsertHere of
                Refl -> paramsSubstInsertedUs (Succ Zero) (x2 : xs) (x2 : w2 : xs) (shiftU Zero w) arms (InsertThere InsertHere)

-- | Open the extended parameter environment after substituting its remaining variables.
openParamsArms ::
    foreach (xs :: List U) (w :: U) (x :: U) (arms :: List U) ->
    substUs
        Zero
        (substParamsU xs x)
        ( substUs
            (Succ Zero)
            (shiftU Zero (substParamsU xs w))
            (substParamsUs (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero xs)) arms)
        )
        :~: substParamsUs (substParamsU xs x : substParamsU xs w : xs) arms
openParamsArms _ _ _ [] = Refl
openParamsArms xs w x (a : as) =
    let w2 = substParamsU xs w
        x2 = substParamsU xs x
     in case openParamsU xs w a of
            Refl -> case substSubstParamsU Zero x2 (UVar Zero : shiftU Zero w2 : shiftUs Zero xs) a of
                Refl -> case substShiftU Zero x2 w2 of
                    Refl -> case substShiftUs Zero x2 xs of
                        Refl -> case openParamsArms xs w x as of Refl -> Refl

-- | Erasing each opened arm substitutes both of its actual arguments.
eraseOpenArms ::
    foreach (w :: Ty) (p :: Expr) (arms :: List Expr) ->
    eraseEs (openPackArms w p arms) :~: substUs Zero (eraseE p) (substUs (Succ Zero) (shiftU Zero (eraseTy w)) (eraseEs arms))
eraseOpenArms _ _ [] = Refl
eraseOpenArms w p (a : as) = case eraseOpenPackBody w p a of Refl -> case eraseOpenArms w p as of Refl -> Refl
