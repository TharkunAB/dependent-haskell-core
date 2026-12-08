{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure constructor-push and telescope-application operations used in the
types of the typing and reduction judgments ('DHCore.Dep.Typing').

They live in a separate module because GHC checks the datatypes of a module
before it certifies its functions.
-}
module DHCore.Dep.Ends (
    nthMay (..),
    lookupNthMay (..),
    slotsPushTy (..),
    conPushTy (..),
    kpushParams (..),
    kpushCoNom (..),
    kpushCoRep (..),
    kpushCoSizeOrd (..),
    kpushNextEq (..),
    kpushXs (..),
    kpushKos (..),
    kpushEs (..),
    pushEvidenceRep (..),
    pushXsR (..),
    pushKosR (..),
    pushEsR (..),
    pushXsOrdR (..),
    pushKosOrdR (..),
    pushEsOrdR (..),
    applyEvidence (..),
    applySlots (..),
    applyOrd (..),
) where

import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The element at a position of a list, if the list is long enough.
nthMay :: List a -> Nat -> Maybe a
nthMay [] _ = Nothing
nthMay (x : _) Zero = Just x
nthMay (_ : xs) (Succ k) = nthMay xs k

-- | The position of a lookup agrees with 'nthMay'.
lookupNthMay :: Lookup xs k x -> nthMay xs k :~: Just x
lookupNthMay LHere = Refl
lookupNthMay (LThere l) = case lookupNthMay l of
    Refl -> Refl

-- | Telescope type of constructor slots in 'WfSlots' de Bruijn order.
slotsPushTy :: List Slot -> Ty
slotsPushTy [] = TMatchability
slotsPushTy (SEx k : slots) = TAll ModeP (TTm (EMatch Unmatchable)) k (slotsPushTy slots)
slotsPushTy (SEq (MkEqn l rt) : slots) = TCoArr l rt (slotsPushTy slots)
slotsPushTy (SEqR (MkEqn l rt) : slots) = TArr ModeP (TTm (EMatch Unmatchable)) TMultMany l (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany rt (slotsPushTy slots))
slotsPushTy (SPrimField _ : slots) = slotsPushTy slots
slotsPushTy (SSizeOrd rel s l rt : slots) = TSizeArr (sizeOrdPred rel s l rt) (slotsPushTy slots)
slotsPushTy (SField pi f : slots) = TPi ModeP Specified pi f (slotsPushTy slots)

{- | Closed telescope type of a constructor over its datatype parameters and
slots, used as the seed for Pico's @build_kpush_co@ (thesis, Figure 5.14).
-}
conPushTy :: List Kind -> List Slot -> Ty
conPushTy [] slots = slotsPushTy slots
conPushTy (k : ks) slots = TAll ModeP (TTm (EMatch Unmatchable)) k (conPushTy ks slots)

-- | Instantiate a constructor push coercion across universal parameters.
kpushParams :: List Kind -> Co -> Co -> Nat -> Co
kpushParams [] _ c _ = c
kpushParams (_ : ks) co c i = kpushParams ks co (CoInst c (CoNth i co)) (Succ i)

-- | Transport one equality witness across a nominal 'TCoArr' push coercion.
kpushCoNom :: Co -> RArg -> RArg
kpushCoNom c (RANom ko) = RANom (CoTrans (CoSym (CoCoArrL (RCoSub c))) (CoTrans ko (CoCoArrR (RCoSub c))))
kpushCoNom c (RARep ko) = RARep (RCoTrans (RCoSym (RCoSub (CoCoArrL (RCoSub c)))) (RCoTrans ko (RCoSub (CoCoArrR (RCoSub c)))))
kpushCoNom _ (RAPhant t u) = RAPhant t u
kpushCoNom _ (RASizeOrd ev) = RASizeOrd ev
kpushCoNom _ (RASizeSub ev) = RASizeSub ev

-- | Transport one equality witness across a non-dependent 'SEqR' push coercion.
kpushCoRep :: Co -> RArg -> RArg
kpushCoRep c (RANom ko) = RANom (CoTrans (CoSym (CoDom c)) (CoTrans ko (CoDom (CoCod c))))
kpushCoRep c (RARep ko) = RARep (RCoTrans (RCoSym (RCoSub (CoDom c))) (RCoTrans ko (RCoSub (CoDom (CoCod c)))))
kpushCoRep _ (RAPhant t u) = RAPhant t u
kpushCoRep _ (RASizeOrd ev) = RASizeOrd ev
kpushCoRep _ (RASizeSub ev) = RASizeSub ev

-- | Transport one size ordering witness across a nominal 'TSizeArr' push coercion.
kpushCoSizeOrd :: Co -> RArg -> RArg
kpushCoSizeOrd c (RASizeOrd ev) =
    RASizeOrd (SOrdCast ev (CoSizeOrdL (CoSizeArrDom (RCoSub c))) (CoSizeOrdR (CoSizeArrDom (RCoSub c))))
kpushCoSizeOrd _ other = other

-- | Advance a push coercion across a nominal equality argument.
kpushNextEq :: Co -> RArg -> Co
kpushNextEq c (RANom ko) = CoCoInst c ko (CoTrans (CoSym (CoCoArrL (RCoSub c))) (CoTrans ko (CoCoArrR (RCoSub c))))
kpushNextEq c (RARep _) = c
kpushNextEq c (RAPhant _ _) = c
kpushNextEq c (RASizeOrd _) = c
kpushNextEq c (RASizeSub _) = c

{- | Existential types of a constructor pushed through a nominal cast via
Pico's @build_kpush_co@ and @cast_kpush_arg@ (thesis, Section 5.9, Figure 5.14).
-}
kpushXs :: List Slot -> Co -> List Ty -> List RArg -> List Expr -> List Ty
kpushXs [] _ _ _ _ = []
kpushXs (SEx KType : slots) c (x : xs) kos es = x : kpushXs slots (CoInst c (CoRefl x)) xs kos es
kpushXs (SEx (KUnboxed _) : slots) c (x : xs) kos es = x : kpushXs slots (CoInst c (CoRefl x)) xs kos es
kpushXs (SEx KType : _) _ [] _ _ = []
kpushXs (SEx (KUnboxed _) : _) _ [] _ _ = []
kpushXs (SEx (KTy _) : slots) c (x : xs) kos es =
    TTm (ECast (unreflect x) (CoKindDom (KCoAllDom (RCoSub c))))
        : kpushXs slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es
kpushXs (SEx (KTy _) : _) _ [] _ _ = []
kpushXs (SEx (KFun _ _ _) : slots) c (x : xs) kos es =
    TCast x (KCoAllDom (RCoSub c)) : kpushXs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushXs (SEx (KFun _ _ _) : _) _ [] _ _ = []
kpushXs (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es =
    TCast x (KCoAllDom (RCoSub c)) : kpushXs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushXs (SEx (KCoFun _ _ _) : _) _ [] _ _ = []
kpushXs (SEq _ : slots) c xs (ko : kos) es = kpushXs slots (kpushNextEq c ko) xs kos es
kpushXs (SEq _ : _) _ _ [] _ = []
kpushXs (SEqR _ : slots) c xs (_ : kos) es = kpushXs slots (CoCod (CoCod c)) xs kos es
kpushXs (SEqR _ : _) _ _ [] _ = []
kpushXs (SPrimField _ : slots) c xs kos (_ : es) = kpushXs slots c xs kos es
kpushXs (SPrimField _ : _) _ _ _ [] = []
kpushXs (SSizeOrd _ _ _ _ : slots) c xs (_ : kos) es = kpushXs slots (CoSizeArrCod c) xs kos es
kpushXs (SSizeOrd _ _ _ _ : _) _ _ [] _ = []
kpushXs (SField _ _ : slots) c xs kos (e : es) = kpushXs slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es
kpushXs (SField _ _ : _) _ _ _ [] = []

{- | Equality coercions of a constructor pushed through a nominal cast via
Pico's @build_kpush_co@ and @cast_kpush_arg@ (thesis, Section 5.9, Figure 5.14).
-}
kpushKos :: List Slot -> Co -> List Ty -> List RArg -> List Expr -> List RArg
kpushKos [] _ _ _ _ = []
kpushKos (SEx KType : slots) c (x : xs) kos es = kpushKos slots (CoInst c (CoRefl x)) xs kos es
kpushKos (SEx (KUnboxed _) : slots) c (x : xs) kos es = kpushKos slots (CoInst c (CoRefl x)) xs kos es
kpushKos (SEx KType : _) _ [] _ _ = []
kpushKos (SEx (KUnboxed _) : _) _ [] _ _ = []
kpushKos (SEx (KTy _) : slots) c (x : xs) kos es =
    kpushKos slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es
kpushKos (SEx (KTy _) : _) _ [] _ _ = []
kpushKos (SEx (KFun _ _ _) : slots) c (x : xs) kos es =
    kpushKos slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushKos (SEx (KFun _ _ _) : _) _ [] _ _ = []
kpushKos (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es =
    kpushKos slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushKos (SEx (KCoFun _ _ _) : _) _ [] _ _ = []
kpushKos (SEq _ : slots) c xs (ko : kos) es = kpushCoNom c ko : kpushKos slots (kpushNextEq c ko) xs kos es
kpushKos (SEq _ : _) _ _ [] _ = []
kpushKos (SEqR _ : slots) c xs (ko : kos) es = kpushCoRep c ko : kpushKos slots (CoCod (CoCod c)) xs kos es
kpushKos (SEqR _ : _) _ _ [] _ = []
kpushKos (SPrimField _ : slots) c xs kos (_ : es) = kpushKos slots c xs kos es
kpushKos (SPrimField _ : _) _ _ _ [] = []
kpushKos (SSizeOrd _ _ _ _ : slots) c xs (ko : kos) es = kpushCoSizeOrd c ko : kpushKos slots (CoSizeArrCod c) xs kos es
kpushKos (SSizeOrd _ _ _ _ : _) _ _ [] _ = []
kpushKos (SField _ _ : slots) c xs kos (e : es) = kpushKos slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es
kpushKos (SField _ _ : _) _ _ _ [] = []

{- | Term fields of a constructor pushed through a nominal cast via Pico's
@build_kpush_co@ and @cast_kpush_arg@ (thesis, Section 5.9, Figure 5.14).
-}
kpushEs :: List Slot -> Co -> List Ty -> List RArg -> List Expr -> List Expr
kpushEs [] _ _ _ _ = []
kpushEs (SEx KType : slots) c (x : xs) kos es = kpushEs slots (CoInst c (CoRefl x)) xs kos es
kpushEs (SEx (KUnboxed _) : slots) c (x : xs) kos es = kpushEs slots (CoInst c (CoRefl x)) xs kos es
kpushEs (SEx KType : _) _ [] _ _ = []
kpushEs (SEx (KUnboxed _) : _) _ [] _ _ = []
kpushEs (SEx (KTy _) : slots) c (x : xs) kos es =
    kpushEs slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es
kpushEs (SEx (KTy _) : _) _ [] _ _ = []
kpushEs (SEx (KFun _ _ _) : slots) c (x : xs) kos es =
    kpushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushEs (SEx (KFun _ _ _) : _) _ [] _ _ = []
kpushEs (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es =
    kpushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es
kpushEs (SEx (KCoFun _ _ _) : _) _ [] _ _ = []
kpushEs (SEq _ : slots) c xs (ko : kos) es = kpushEs slots (kpushNextEq c ko) xs kos es
kpushEs (SEq _ : _) _ _ [] _ = []
kpushEs (SEqR _ : slots) c xs (_ : kos) es = kpushEs slots (CoCod (CoCod c)) xs kos es
kpushEs (SEqR _ : _) _ _ [] _ = []
kpushEs (SPrimField _ : slots) c xs kos (e : es) = e : kpushEs slots c xs kos es
kpushEs (SPrimField _ : _) _ _ _ [] = []
kpushEs (SSizeOrd _ _ _ _ : slots) c xs (_ : kos) es = kpushEs slots (CoSizeArrCod c) xs kos es
kpushEs (SSizeOrd _ _ _ _ : _) _ _ [] _ = []
kpushEs (SField _ _ : slots) c xs kos (e : es) = ECast e (CoPiDom c) : kpushEs slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es
kpushEs (SField _ _ : _) _ _ _ [] = []

-- | Transport equality evidence across a representational constructor push.
pushEvidenceRep :: Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> RArg -> RArg
pushEvidenceRep j rco xs k kos0 es0 (RANom c) = RANom (CoTrans (CoSym (CoFieldR j k xs kos0 es0 rco)) (CoTrans c (CoFieldR j (Succ k) xs kos0 es0 rco)))
pushEvidenceRep j rco xs k kos0 es0 (RARep c) = RARep (RCoTrans (RCoSym (RCoField j k xs kos0 es0 rco)) (RCoTrans c (RCoField j (Succ k) xs kos0 es0 rco)))
pushEvidenceRep _ _ _ _ _ _ (RAPhant t u) = RAPhant t u
pushEvidenceRep j rco xs k kos0 es0 (RASizeOrd ev) =
    RASizeOrd (SOrdCast ev (CoFieldR j k xs kos0 es0 rco) (CoFieldR j (Succ k) xs kos0 es0 rco))
pushEvidenceRep _ _ _ _ _ _ (RASizeSub ev) = RASizeSub ev

-- | The existential types of a constructor pushed through a representational cast.
pushXsR :: List Slot -> Nat -> RCo -> List Ty -> Nat -> List Ty -> List RArg -> List Expr -> List Ty
pushXsR [] _ _ _ _ _ _ _ = []
pushXsR (SEx KType : slots) j rco (x : xs) k xs0 kos0 es0 = x : pushXsR slots j rco xs k xs0 kos0 es0
pushXsR (SEx (KUnboxed _) : slots) j rco (x : xs) k xs0 kos0 es0 = x : pushXsR slots j rco xs k xs0 kos0 es0
pushXsR (SEx KType : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] k xs0 kos0 es0
pushXsR (SEx (KUnboxed _) : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] k xs0 kos0 es0
pushXsR (SEx (KTy _) : slots) j rco (x : xs) k xs0 kos0 es0 =
    TTm (ECast (unreflect x) (CoFieldR j k xs0 kos0 es0 rco)) : pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SEx (KTy _) : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] (Succ k) xs0 kos0 es0
pushXsR (SEx (KFun _ _ _) : slots) j rco (x : xs) k xs0 kos0 es0 =
    TCast x (KCoAllDom (RCoSub (CoFieldR j k xs0 kos0 es0 rco))) : pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SEx (KFun _ _ _) : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] (Succ k) xs0 kos0 es0
pushXsR (SEx (KCoFun _ _ _) : slots) j rco (x : xs) k xs0 kos0 es0 =
    TCast x (KCoAllDom (RCoSub (CoFieldR j k xs0 kos0 es0 rco))) : pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SEx (KCoFun _ _ _) : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] (Succ k) xs0 kos0 es0
pushXsR (SEq _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsR (SEqR _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsR (SSizeOrd _ _ _ _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsR (SField _ _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SPrimField _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ k) xs0 kos0 es0

-- | The equation coercions of a constructor pushed through a representational cast.
pushKosR :: List Slot -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List RArg
pushKosR [] _ _ _ _ _ _ _ _ = []
pushKosR (SEx KType : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs k kos es kos0 es0
pushKosR (SEx (KUnboxed _) : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs k kos es kos0 es0
pushKosR (SEx (KTy _) : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SEx (KCoFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SEq _ : slots) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosR (SEqR _ : slots) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosR (SSizeOrd _ _ _ _ : slots) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosR (SEq _ : slots) j rco xs k [] es kos0 es0 = pushKosR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosR (SEqR _ : slots) j rco xs k [] es kos0 es0 = pushKosR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosR (SSizeOrd _ _ _ _ : slots) j rco xs k [] es kos0 es0 = pushKosR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosR (SField _ _ : slots) j rco xs k kos (_ : es) kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SPrimField _ : slots) j rco xs k kos (_ : es) kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SField _ _ : slots) j rco xs k kos [] kos0 es0 = pushKosR slots j rco xs (Succ k) kos [] kos0 es0
pushKosR (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = pushKosR slots j rco xs (Succ k) kos [] kos0 es0

-- | The fields of a constructor pushed through a representational cast.
pushEsR :: List Slot -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List Expr
pushEsR [] _ _ _ _ _ _ _ _ = []
pushEsR (SEx KType : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs k kos es kos0 es0
pushEsR (SEx (KUnboxed _) : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs k kos es kos0 es0
pushEsR (SEx (KTy _) : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SEx (KCoFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SEq _ : slots) j rco xs k (_ : kos) es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsR (SEqR _ : slots) j rco xs k (_ : kos) es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsR (SSizeOrd _ _ _ _ : slots) j rco xs k (_ : kos) es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsR (SEq _ : slots) j rco xs k [] es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsR (SEqR _ : slots) j rco xs k [] es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsR (SSizeOrd _ _ _ _ : slots) j rco xs k [] es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsR (SField _ _ : slots) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SPrimField _ : slots) j rco xs k kos (e : es) kos0 es0 = e : pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SField _ _ : slots) j rco xs k kos [] kos0 es0 = pushEsR slots j rco xs (Succ k) kos [] kos0 es0
pushEsR (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = pushEsR slots j rco xs (Succ k) kos [] kos0 es0

-- | The existential types of a constructor pushed through a representational cast, by tags.
pushXsOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List Ty -> List RArg -> List Expr -> List Ty
pushXsOrdR [] _ _ _ _ _ _ _ = []
pushXsOrdR (TagTy : ord) j rco (x : xs) k xs0 kos0 es0 = x : pushXsOrdR ord j rco xs k xs0 kos0 es0
pushXsOrdR (TagTy : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] k xs0 kos0 es0
pushXsOrdR (TagTyK : ord) j rco (x : xs) k xs0 kos0 es0 =
    TTm (ECast (unreflect x) (CoFieldR j k xs0 kos0 es0 rco)) : pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyK : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyArr : ord) j rco (x : xs) k xs0 kos0 es0 =
    TCast x (KCoAllDom (RCoSub (CoFieldR j k xs0 kos0 es0 rco))) : pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyArr : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] (Succ k) xs0 kos0 es0
pushXsOrdR (TagCo : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdR (TagTm : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagPrim : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0

-- | The equation coercions of a constructor pushed through a representational cast, by tags.
pushKosOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List RArg
pushKosOrdR [] _ _ _ _ _ _ _ _ = []
pushKosOrdR (TagTy : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs k kos es kos0 es0
pushKosOrdR (TagTyK : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagTyArr : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagCo : ord) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosOrdR ord j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosOrdR (TagCo : ord) j rco xs k [] es kos0 es0 = pushKosOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosOrdR (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagTm : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushKosOrdR (TagPrim : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0

-- | The fields of a constructor pushed through a representational cast, by tags.
pushEsOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List Expr
pushEsOrdR [] _ _ _ _ _ _ _ _ = []
pushEsOrdR (TagTy : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs k kos es kos0 es0
pushEsOrdR (TagTyK : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagTyArr : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = pushEsOrdR ord j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsOrdR (TagCo : ord) j rco xs k [] es kos0 es0 = pushEsOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsOrdR (TagTm : ord) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagPrim : ord) j rco xs k kos (e : es) kos0 es0 = e : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagTm : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushEsOrdR (TagPrim : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0

-- | Apply one coercion argument to a branch expression.
applyEvidence :: Expr -> RArg -> Expr
applyEvidence f (RANom c) = ECoApp f c
applyEvidence f (RARep r) = ECoAppR f r
applyEvidence f (RAPhant t _) = ECoAppR f (RCoRefl t)
applyEvidence f (RASizeOrd ev) = ESizeOrdApp f ev
applyEvidence f (RASizeSub ev) = ESizeSubApp f ev

-- | Apply the arguments specified by the constructor telescope.
applySlots :: List Slot -> Expr -> List Ty -> List RArg -> List Expr -> Expr
applySlots [] f _ _ _ = f
applySlots (SEx _ : slots) f (x : xs) kos es = applySlots slots (ETApp f x) xs kos es
applySlots (SEx _ : _) f [] _ _ = f
applySlots (SEq _ : slots) f xs (c : kos) es = applySlots slots (applyEvidence f c) xs kos es
applySlots (SEqR _ : slots) f xs (c : kos) es = applySlots slots (applyEvidence f c) xs kos es
applySlots (SSizeOrd _ _ _ _ : slots) f xs (c : kos) es = applySlots slots (applyEvidence f c) xs kos es
applySlots (SEq _ : _) f _ [] _ = f
applySlots (SEqR _ : _) f _ [] _ = f
applySlots (SSizeOrd _ _ _ _ : _) f _ [] _ = f
applySlots (SField _ _ : slots) f xs kos (e : es) = applySlots slots (EApp f e) xs kos es
applySlots (SPrimField _ : slots) f xs kos (e : es) = applySlots slots (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es
applySlots (SField _ _ : _) f _ _ [] = f
applySlots (SPrimField _ : _) f _ _ [] = f

-- | 'applySlots' on the tags of a telescope. See 'SlotTag'.
applyOrd :: List SlotTag -> Expr -> List Ty -> List RArg -> List Expr -> Expr
applyOrd [] f _ _ _ = f
applyOrd (TagTy : ord) f (x : xs) kos es = applyOrd ord (ETApp f x) xs kos es
applyOrd (TagTy : _) f [] _ _ = f
applyOrd (TagTyK : ord) f (x : xs) kos es = applyOrd ord (ETApp f x) xs kos es
applyOrd (TagTyK : _) f [] _ _ = f
applyOrd (TagTyArr : ord) f (x : xs) kos es = applyOrd ord (ETApp f x) xs kos es
applyOrd (TagTyArr : _) f [] _ _ = f
applyOrd (TagCo : ord) f xs (c : kos) es = applyOrd ord (applyEvidence f c) xs kos es
applyOrd (TagCo : _) f _ [] _ = f
applyOrd (TagTm : ord) f xs kos (e : es) = applyOrd ord (EApp f e) xs kos es
applyOrd (TagPrim : ord) f xs kos (e : es) = applyOrd ord (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es
applyOrd (TagTm : _) f _ _ [] = f
applyOrd (TagPrim : _) f _ _ [] = f
