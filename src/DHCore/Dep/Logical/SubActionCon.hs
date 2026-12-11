{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Constructor commutations of the list action]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each lemma states that @actXAt n c sl@ commutes with one constructor. It is
the lemma of the same name in the closed form (@closeXAt c sl@ in
"DHCore.Dep.Logical.NbE") at a general target length @n@. The closed form is
the instance @n = 'Zero'@ (see Note [The list action] in
"DHCore.Dep.Logical.SubAction"). The proofs are by induction on the list. The
step for 'SLCons' is the step of the closed lemma, with @n@ passed along. The
nil clause, @shiftXAtN n c@, is by induction on @n@: each shift at cutoff @c@
commutes with the constructor by the definition of the shift.

The constructors of 'Entry' need no lemma. 'actEntryAt' is defined
constructor by constructor, so the commutation holds by definition. The
shift laws are 'actEShift' and 'actTyShift' of "DHCore.Dep.Logical.SubAction".

Not covered, and needed only where the closed proofs use them: the lemmas for
the helper functions @tConApp@, @mkRetFun@, @lowerTy@, @instTm@, @instTy@,
@instCo@, @instRCo@, @galtTy@, @altTy@ and @substParamsD@. Each one needs a
shift lemma for the helper.
-}
module DHCore.Dep.Logical.SubActionCon (
    actKindAtType (..),
    actKindAtTy (..),
    actTyAtMatch (..),
    actTyAtMultiplicity (..),
    actTyAtPrim (..),
    actTyAtArr (..),
    actTyAtPi (..),
    actTyAtAll (..),
    actTyAtCoArr (..),
    actTyAtCoArrR (..),
    actEAtVarZero (..),
    actEAtMatch (..),
    actEAtMultOne (..),
    actEAtMultMany (..),
    actEAtMultMul (..),
    actEAtLit (..),
    actEAtLam (..),
    actEAtLamR (..),
    actEAtApp (..),
    actEAtTLam (..),
    actEAtTApp (..),
    actEAtCoLam (..),
    actEAtCoLamR (..),
    actEAtCoApp (..),
    actEAtCoAppR (..),
    actEAtCast (..),
    actEAtCastR (..),
    actEAtCon (..),
    actEAtCaseMatch (..),
    actEAtCaseLit (..),
    actEAtCase (..),
    actEAtCaseR (..),
    actEAtLet (..),
    actEAtAbsurd (..),
    actEsAtNil (..),
    actEsAtCons (..),
    actTysAtNil (..),
    actTysAtCons (..),
    actRArgsAtNil (..),
    actRArgsAtConsNom (..),
    actRArgsAtConsRep (..),
    actEAtShift (..),
    actTyAtShift (..),
    actEntryAtShift (..),
    shiftTyAtNConApp (..),
    actTyAtConApp (..),
    shiftRArgAtNNom (..),
    actRArgNom (..),
    shiftCoAtNRefl (..),
    actCoRefl (..),
    shiftTyAtNUnit (..),
    actTyUnit (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Logical.NbE (SubList (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Reflect (shiftCohEvidence (..))
import DHCore.Dep.Retained
import DHCore.Dep.StepLemmas (shiftApplyTyArgs (..), substApplyTyArgs (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

actKindAtType :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actKindAt n c sl KType :~: KType
actKindAtType Zero _ SLNil = Refl
actKindAtType (Succ n) c SLNil = case actKindAtType n c SLNil of Refl -> Refl
actKindAtType n c (SLCons _ _ rest) = case actKindAtType n (Succ c) rest of Refl -> Refl

actKindAtTy :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (a :: Ty) -> actKindAt n c sl (KTy a) :~: KTy (actTyAt n c sl a)
actKindAtTy Zero _ SLNil _ = Refl
actKindAtTy (Succ n) c SLNil v0 = case actKindAtTy n c SLNil v0 of Refl -> Refl
actKindAtTy n c (SLCons _ _ rest) a = case actKindAtTy n (Succ c) rest a of Refl -> Refl

actTyAtMatch :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actTyAt n c sl TMatchability :~: TMatchability
actTyAtMatch Zero _ SLNil = Refl
actTyAtMatch (Succ n) c SLNil = case actTyAtMatch n c SLNil of Refl -> Refl
actTyAtMatch n c (SLCons _ _ rest) = case actTyAtMatch n (Succ c) rest of Refl -> Refl

actTyAtMultiplicity :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actTyAt n c sl TMultiplicity :~: TMultiplicity
actTyAtMultiplicity Zero _ SLNil = Refl
actTyAtMultiplicity (Succ n) c SLNil = case actTyAtMultiplicity n c SLNil of Refl -> Refl
actTyAtMultiplicity n c (SLCons _ _ rest) = case actTyAtMultiplicity n (Succ c) rest of Refl -> Refl

actTyAtPrim :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (p :: PrimTy) -> actTyAt n c sl (TPrim p) :~: TPrim p
actTyAtPrim Zero _ SLNil _ = Refl
actTyAtPrim (Succ n) c SLNil v0 = case actTyAtPrim n c SLNil v0 of Refl -> Refl
actTyAtPrim n c (SLCons _ _ rest) p = case actTyAtPrim n (Succ c) rest p of Refl -> Refl

actTyAtArr :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (tm :: TermMode) (mf :: Ty) (mp :: Ty) (a :: Ty) (b :: Ty) -> actTyAt n c sl (TArr tm mf mp a b) :~: TArr tm (actTyAt n c sl mf) (actTyAt n c sl mp) (actTyAt n c sl a) (actTyAt n c sl b)
actTyAtArr Zero _ SLNil _ _ _ _ _ = Refl
actTyAtArr (Succ n) c SLNil v0 v1 v2 v3 v4 = case actTyAtArr n c SLNil v0 v1 v2 v3 v4 of Refl -> Refl
actTyAtArr n c (SLCons _ _ rest) tm mf mp a b = case actTyAtArr n (Succ c) rest tm mf mp a b of Refl -> Refl

actTyAtPi :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) -> actTyAt n c sl (TPi tm vis mp a b) :~: TPi tm vis (actTyAt n c sl mp) (actTyAt n c sl a) (actTyAt n (Succ c) sl b)
actTyAtPi Zero _ SLNil _ _ _ _ _ = Refl
actTyAtPi (Succ n) c SLNil v0 v1 v2 v3 v4 = case actTyAtPi n c SLNil v0 v1 v2 v3 v4 of Refl -> Refl
actTyAtPi n c (SLCons k0 e0 rest) tm vis mp a b =
    case actTyAtPi n (Succ c) rest tm vis mp a b of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actTyAtAll :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (tm :: TermMode) (mf :: Ty) (k :: Kind) (b :: Ty) -> actTyAt n c sl (TAll tm mf k b) :~: TAll tm (actTyAt n c sl mf) (actKindAt n c sl k) (actTyAt n (Succ c) sl b)
actTyAtAll Zero _ SLNil _ _ _ _ = Refl
actTyAtAll (Succ n) c SLNil v0 v1 v2 v3 = case actTyAtAll n c SLNil v0 v1 v2 v3 of Refl -> Refl
actTyAtAll n c (SLCons k0 e0 rest) tm mf k b =
    case actTyAtAll n (Succ c) rest tm mf k b of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actTyAtCoArr :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) (b :: Ty) -> actTyAt n c sl (TCoArr t1 t2 b) :~: TCoArr (actTyAt n c sl t1) (actTyAt n c sl t2) (actTyAt n (Succ c) sl b)
actTyAtCoArr Zero _ SLNil _ _ _ = Refl
actTyAtCoArr (Succ n) c SLNil v0 v1 v2 = case actTyAtCoArr n c SLNil v0 v1 v2 of Refl -> Refl
actTyAtCoArr n c (SLCons k0 e0 rest) t1 t2 b =
    case actTyAtCoArr n (Succ c) rest t1 t2 b of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actTyAtCoArrR :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) (b :: Ty) -> actTyAt n c sl (TCoArrR t1 t2 b) :~: TCoArrR (actTyAt n c sl t1) (actTyAt n c sl t2) (actTyAt n (Succ c) sl b)
actTyAtCoArrR Zero _ SLNil _ _ _ = Refl
actTyAtCoArrR (Succ n) c SLNil v0 v1 v2 = case actTyAtCoArrR n c SLNil v0 v1 v2 of Refl -> Refl
actTyAtCoArrR n c (SLCons k0 e0 rest) t1 t2 b =
    case actTyAtCoArrR n (Succ c) rest t1 t2 b of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actEAtVarZero :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actEAt n (Succ c) sl (EVar Zero) :~: EVar Zero
actEAtVarZero Zero _ SLNil = Refl
actEAtVarZero (Succ n) c SLNil = case actEAtVarZero n c SLNil of Refl -> Refl
actEAtVarZero n c (SLCons _ _ rest) = case actEAtVarZero n (Succ c) rest of Refl -> Refl

actEAtMatch :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (m :: MatchFlag) -> actEAt n c sl (EMatch m) :~: EMatch m
actEAtMatch Zero _ SLNil _ = Refl
actEAtMatch (Succ n) c SLNil v0 = case actEAtMatch n c SLNil v0 of Refl -> Refl
actEAtMatch n c (SLCons _ _ rest) m = case actEAtMatch n (Succ c) rest m of Refl -> Refl

actEAtMultOne :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actEAt n c sl EMultOne :~: EMultOne
actEAtMultOne Zero _ SLNil = Refl
actEAtMultOne (Succ n) c SLNil = case actEAtMultOne n c SLNil of Refl -> Refl
actEAtMultOne n c (SLCons _ _ rest) = case actEAtMultOne n (Succ c) rest of Refl -> Refl

actEAtMultMany :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actEAt n c sl EMultMany :~: EMultMany
actEAtMultMany Zero _ SLNil = Refl
actEAtMultMany (Succ n) c SLNil = case actEAtMultMany n c SLNil of Refl -> Refl
actEAtMultMany n c (SLCons _ _ rest) = case actEAtMultMany n (Succ c) rest of Refl -> Refl

actEAtMultMul :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (p :: Expr) (q :: Expr) -> actEAt n c sl (EMultMul p q) :~: EMultMul (actEAt n c sl p) (actEAt n c sl q)
actEAtMultMul Zero _ SLNil _ _ = Refl
actEAtMultMul (Succ n) c SLNil v0 v1 = case actEAtMultMul n c SLNil v0 v1 of Refl -> Refl
actEAtMultMul n c (SLCons _ _ rest) p q = case actEAtMultMul n (Succ c) rest p q of Refl -> Refl

actEAtLit :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (l :: PrimLit) -> actEAt n c sl (ELit l) :~: ELit l
actEAtLit Zero _ SLNil _ = Refl
actEAtLit (Succ n) c SLNil v0 = case actEAtLit n c SLNil v0 of Refl -> Refl
actEAtLit n c (SLCons _ _ rest) l = case actEAtLit n (Succ c) rest l of Refl -> Refl

actEAtLam :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (tm :: TermMode) (mp :: Ty) (a :: Ty) (body :: Expr) -> actEAt n c sl (ELam tm mp a body) :~: ELam tm (actTyAt n c sl mp) (actTyAt n c sl a) (actEAt n (Succ c) sl body)
actEAtLam Zero _ SLNil _ _ _ _ = Refl
actEAtLam (Succ n) c SLNil v0 v1 v2 v3 = case actEAtLam n c SLNil v0 v1 v2 v3 of Refl -> Refl
actEAtLam n c (SLCons k0 e0 rest) tm mp a body =
    case actEAtLam n (Succ c) rest tm mp a body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actEAtLamR :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) -> actEAt n c sl (ELamR tm vis mp a body) :~: ELamR tm vis (actTyAt n c sl mp) (actTyAt n c sl a) (actEAt n (Succ c) sl body)
actEAtLamR Zero _ SLNil _ _ _ _ _ = Refl
actEAtLamR (Succ n) c SLNil v0 v1 v2 v3 v4 = case actEAtLamR n c SLNil v0 v1 v2 v3 v4 of Refl -> Refl
actEAtLamR n c (SLCons k0 e0 rest) tm vis mp a body =
    case actEAtLamR n (Succ c) rest tm vis mp a body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actEAtApp :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (f :: Expr) (u :: Expr) -> actEAt n c sl (EApp f u) :~: EApp (actEAt n c sl f) (actEAt n c sl u)
actEAtApp Zero _ SLNil _ _ = Refl
actEAtApp (Succ n) c SLNil v0 v1 = case actEAtApp n c SLNil v0 v1 of Refl -> Refl
actEAtApp n c (SLCons _ _ rest) f u = case actEAtApp n (Succ c) rest f u of Refl -> Refl

actEAtTLam :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (tm :: TermMode) (k :: Kind) (body :: Expr) -> actEAt n c sl (ETLam tm k body) :~: ETLam tm (actKindAt n c sl k) (actEAt n (Succ c) sl body)
actEAtTLam Zero _ SLNil _ _ _ = Refl
actEAtTLam (Succ n) c SLNil v0 v1 v2 = case actEAtTLam n c SLNil v0 v1 v2 of Refl -> Refl
actEAtTLam n c (SLCons k0 e0 rest) tm k body =
    case actEAtTLam n (Succ c) rest tm k body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actEAtTApp :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (f :: Expr) (t :: Ty) -> actEAt n c sl (ETApp f t) :~: ETApp (actEAt n c sl f) (actTyAt n c sl t)
actEAtTApp Zero _ SLNil _ _ = Refl
actEAtTApp (Succ n) c SLNil v0 v1 = case actEAtTApp n c SLNil v0 v1 of Refl -> Refl
actEAtTApp n c (SLCons _ _ rest) f t = case actEAtTApp n (Succ c) rest f t of Refl -> Refl

actEAtCoLam :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) (body :: Expr) -> actEAt n c sl (ECoLam t1 t2 body) :~: ECoLam (actTyAt n c sl t1) (actTyAt n c sl t2) (actEAt n (Succ c) sl body)
actEAtCoLam Zero _ SLNil _ _ _ = Refl
actEAtCoLam (Succ n) c SLNil v0 v1 v2 = case actEAtCoLam n c SLNil v0 v1 v2 of Refl -> Refl
actEAtCoLam n c (SLCons k0 e0 rest) t1 t2 body =
    case actEAtCoLam n (Succ c) rest t1 t2 body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actEAtCoLamR :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) (body :: Expr) -> actEAt n c sl (ECoLamR t1 t2 body) :~: ECoLamR (actTyAt n c sl t1) (actTyAt n c sl t2) (actEAt n (Succ c) sl body)
actEAtCoLamR Zero _ SLNil _ _ _ = Refl
actEAtCoLamR (Succ n) c SLNil v0 v1 v2 = case actEAtCoLamR n c SLNil v0 v1 v2 of Refl -> Refl
actEAtCoLamR n c (SLCons k0 e0 rest) t1 t2 body =
    case actEAtCoLamR n (Succ c) rest t1 t2 body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actEAtCoApp :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (f :: Expr) (co :: Co) -> actEAt n c sl (ECoApp f co) :~: ECoApp (actEAt n c sl f) (actCoAt n c sl co)
actEAtCoApp Zero _ SLNil _ _ = Refl
actEAtCoApp (Succ n) c SLNil v0 v1 = case actEAtCoApp n c SLNil v0 v1 of Refl -> Refl
actEAtCoApp n c (SLCons _ _ rest) f co = case actEAtCoApp n (Succ c) rest f co of Refl -> Refl

actEAtCoAppR :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (f :: Expr) (rco :: RCo) -> actEAt n c sl (ECoAppR f rco) :~: ECoAppR (actEAt n c sl f) (actRCoAt n c sl rco)
actEAtCoAppR Zero _ SLNil _ _ = Refl
actEAtCoAppR (Succ n) c SLNil v0 v1 = case actEAtCoAppR n c SLNil v0 v1 of Refl -> Refl
actEAtCoAppR n c (SLCons _ _ rest) f rco = case actEAtCoAppR n (Succ c) rest f rco of Refl -> Refl

actEAtCast :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (e :: Expr) (co :: Co) -> actEAt n c sl (ECast e co) :~: ECast (actEAt n c sl e) (actCoAt n c sl co)
actEAtCast Zero _ SLNil _ _ = Refl
actEAtCast (Succ n) c SLNil v0 v1 = case actEAtCast n c SLNil v0 v1 of Refl -> Refl
actEAtCast n c (SLCons _ _ rest) e co = case actEAtCast n (Succ c) rest e co of Refl -> Refl

actEAtCastR :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (e :: Expr) (rco :: RCo) -> actEAt n c sl (ECastR e rco) :~: ECastR (actEAt n c sl e) (actRCoAt n c sl rco)
actEAtCastR Zero _ SLNil _ _ = Refl
actEAtCastR (Succ n) c SLNil v0 v1 = case actEAtCastR n c SLNil v0 v1 of Refl -> Refl
actEAtCastR n c (SLCons _ _ rest) e rco = case actEAtCastR n (Succ c) rest e rco of Refl -> Refl

actEAtCon ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    actEAt n c sl (ECon d j ts ord xs kos es) :~: ECon d j (actTysAt n c sl ts) ord (actTysAt n c sl xs) (actRArgsAt n c sl kos) (actEsAt n c sl es)
actEAtCon Zero _ SLNil _ _ _ _ _ _ _ = Refl
actEAtCon (Succ n) c SLNil v0 v1 v2 v3 v4 v5 v6 = case actEAtCon n c SLNil v0 v1 v2 v3 v4 v5 v6 of Refl -> Refl
actEAtCon n c (SLCons _ _ rest) d j ts ord xs kos es =
    case actEAtCon n (Succ c) rest d j ts ord xs kos es of Refl -> Refl

actEAtCaseMatch ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (e :: Expr) (r :: Ty) (m :: Expr) (u :: Expr) ->
    actEAt n c sl (ECaseMatch e r m u) :~: ECaseMatch (actEAt n c sl e) (actTyAt n c sl r) (actEAt n c sl m) (actEAt n c sl u)
actEAtCaseMatch Zero _ SLNil _ _ _ _ = Refl
actEAtCaseMatch (Succ n) c SLNil v0 v1 v2 v3 = case actEAtCaseMatch n c SLNil v0 v1 v2 v3 of Refl -> Refl
actEAtCaseMatch n c (SLCons _ _ rest) e r m u =
    case actEAtCaseMatch n (Succ c) rest e r m u of Refl -> Refl

actEAtCaseLit ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (e :: Expr) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    actEAt n c sl (ECaseLit e r ks arms def) :~: ECaseLit (actEAt n c sl e) (actTyAt n c sl r) ks (actEsAt n (Succ c) sl arms) (actEAt n (Succ c) sl def)
actEAtCaseLit Zero _ SLNil _ _ _ _ _ = Refl
actEAtCaseLit (Succ n) c SLNil v0 v1 v2 v3 v4 = case actEAtCaseLit n c SLNil v0 v1 v2 v3 v4 of Refl -> Refl
actEAtCaseLit n c (SLCons k0 e0 rest) e r ks arms def =
    case actEAtCaseLit n (Succ c) rest e r ks arms def of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actEAtCase ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (q :: Ty) (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    actEAt n c sl (ECase q e r alts) :~: ECase (actTyAt n c sl q) (actEAt n c sl e) (actTyAt n c sl r) (actEsAt n c sl alts)
actEAtCase Zero _ SLNil _ _ _ _ = Refl
actEAtCase (Succ n) c SLNil v0 v1 v2 v3 = case actEAtCase n c SLNil v0 v1 v2 v3 of Refl -> Refl
actEAtCase n c (SLCons _ _ rest) q e r alts =
    case actEAtCase n (Succ c) rest q e r alts of Refl -> Refl

actEAtCaseR ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (q :: Ty) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    actEAt n c sl (ECaseR q i e co r alts) :~: ECaseR (actTyAt n c sl q) (actTyAt n c sl i) (actEAt n c sl e) (actCoAt n c sl co) (actTyAt n c sl r) (actEsAt n c sl alts)
actEAtCaseR Zero _ SLNil _ _ _ _ _ _ = Refl
actEAtCaseR (Succ n) c SLNil v0 v1 v2 v3 v4 v5 = case actEAtCaseR n c SLNil v0 v1 v2 v3 v4 v5 of Refl -> Refl
actEAtCaseR n c (SLCons _ _ rest) q i e co r alts =
    case actEAtCaseR n (Succ c) rest q i e co r alts of Refl -> Refl

actEAtLet ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (mp :: Ty) (a :: Ty) (e :: Expr) (body :: Expr) ->
    actEAt n c sl (ELet mp a e body) :~: ELet (actTyAt n c sl mp) (actTyAt n c sl a) (actEAt n c sl e) (actEAt n (Succ c) sl body)
actEAtLet Zero _ SLNil _ _ _ _ = Refl
actEAtLet (Succ n) c SLNil v0 v1 v2 v3 = case actEAtLet n c SLNil v0 v1 v2 v3 of Refl -> Refl
actEAtLet n c (SLCons k0 e0 rest) mp a e body =
    case actEAtLet n (Succ c) rest mp a e body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

actEAtAbsurd ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (r :: Ty) (co :: Co) ->
    actEAt n c sl (EAbsurd r co) :~: EAbsurd (actTyAt n c sl r) (actCoAt n c sl co)
actEAtAbsurd Zero _ SLNil _ _ = Refl
actEAtAbsurd (Succ n) c SLNil v0 v1 = case actEAtAbsurd n c SLNil v0 v1 of Refl -> Refl
actEAtAbsurd n c (SLCons _ _ rest) r co = case actEAtAbsurd n (Succ c) rest r co of Refl -> Refl

actEsAtNil :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actEsAt n c sl [] :~: []
actEsAtNil Zero _ SLNil = Refl
actEsAtNil (Succ n) c SLNil = case actEsAtNil n c SLNil of Refl -> Refl
actEsAtNil n c (SLCons _ _ rest) = case actEsAtNil n (Succ c) rest of Refl -> Refl

actEsAtCons :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (e :: Expr) (es :: List Expr) -> actEsAt n c sl (e : es) :~: actEAt n c sl e : actEsAt n c sl es
actEsAtCons Zero _ SLNil _ _ = Refl
actEsAtCons (Succ n) c SLNil v0 v1 = case actEsAtCons n c SLNil v0 v1 of Refl -> Refl
actEsAtCons n c (SLCons _ _ rest) e es = case actEsAtCons n (Succ c) rest e es of Refl -> Refl

actTysAtNil :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actTysAt n c sl [] :~: []
actTysAtNil Zero _ SLNil = Refl
actTysAtNil (Succ n) c SLNil = case actTysAtNil n c SLNil of Refl -> Refl
actTysAtNil n c (SLCons _ _ rest) = case actTysAtNil n (Succ c) rest of Refl -> Refl

actTysAtCons :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t :: Ty) (ts :: List Ty) -> actTysAt n c sl (t : ts) :~: actTyAt n c sl t : actTysAt n c sl ts
actTysAtCons Zero _ SLNil _ _ = Refl
actTysAtCons (Succ n) c SLNil v0 v1 = case actTysAtCons n c SLNil v0 v1 of Refl -> Refl
actTysAtCons n c (SLCons _ _ rest) t ts = case actTysAtCons n (Succ c) rest t ts of Refl -> Refl

actRArgsAtNil :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actRArgsAt n c sl [] :~: []
actRArgsAtNil Zero _ SLNil = Refl
actRArgsAtNil (Succ n) c SLNil = case actRArgsAtNil n c SLNil of Refl -> Refl
actRArgsAtNil n c (SLCons _ _ rest) = case actRArgsAtNil n (Succ c) rest of Refl -> Refl

actRArgsAtConsNom :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (co :: Co) (kos :: List RArg) -> actRArgsAt n c sl (RANom co : kos) :~: RANom (actCoAt n c sl co) : actRArgsAt n c sl kos
actRArgsAtConsNom Zero _ SLNil _ _ = Refl
actRArgsAtConsNom (Succ n) c SLNil v0 v1 = case actRArgsAtConsNom n c SLNil v0 v1 of Refl -> Refl
actRArgsAtConsNom n c (SLCons _ _ rest) co kos = case actRArgsAtConsNom n (Succ c) rest co kos of Refl -> Refl

actRArgsAtConsRep :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (rco :: RCo) (kos :: List RArg) -> actRArgsAt n c sl (RARep rco : kos) :~: RARep (actRCoAt n c sl rco) : actRArgsAt n c sl kos
actRArgsAtConsRep Zero _ SLNil _ _ = Refl
actRArgsAtConsRep (Succ n) c SLNil v0 v1 = case actRArgsAtConsRep n c SLNil v0 v1 of Refl -> Refl
actRArgsAtConsRep n c (SLCons _ _ rest) rco kos = case actRArgsAtConsRep n (Succ c) rest rco kos of Refl -> Refl

-- | The list action commutes with a shift at cutoff 'Zero' of an expression.
actEAtShift :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (e :: Expr) -> actEAt n (Succ c) sl (shiftE Zero e) :~: shiftE Zero (actEAt n c sl e)
actEAtShift n c sl e = actEShift Zero c n LEZero sl e

-- | The list action commutes with a shift at cutoff 'Zero' of a type.
actTyAtShift :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t :: Ty) -> actTyAt n (Succ c) sl (shiftTy Zero t) :~: shiftTy Zero (actTyAt n c sl t)
actTyAtShift n c sl t = actTyShift Zero c n LEZero sl t

-- | The list action commutes with a shift at cutoff 'Zero' of an entry.
actEntryAtShift :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (en :: Entry) -> actEntryAt n (Succ c) sl (shiftEntry Zero en) :~: shiftEntry Zero (actEntryAt n c sl en)
actEntryAtShift n c sl (EType k) = case actKindShift Zero c n LEZero sl k of Refl -> Refl
actEntryAtShift n c sl (ETerm a) = case actTyShift Zero c n LEZero sl a of Refl -> Refl
actEntryAtShift n c sl (ERet a) = case actTyShift Zero c n LEZero sl a of Refl -> Refl
actEntryAtShift n c sl (ETypeR a) = case actTyShift Zero c n LEZero sl a of Refl -> Refl
actEntryAtShift n c sl (ECoer t1 t2) = case actTyShift Zero c n LEZero sl t1 of
    Refl -> case actTyShift Zero c n LEZero sl t2 of Refl -> Refl
actEntryAtShift n c sl (ECoerR t1 t2) = case actTyShift Zero c n LEZero sl t1 of
    Refl -> case actTyShift Zero c n LEZero sl t2 of Refl -> Refl
actEntryAtShift n c sl (ESizeOrd p) = case actTyShift Zero c n LEZero sl p of Refl -> Refl
actEntryAtShift n c sl (ESizeSub a b) = case actTyShift Zero c n LEZero sl a of
    Refl -> case actTyShift Zero c n LEZero sl b of Refl -> Refl

-- | @n@ shifts commute with 'tConApp'.
shiftTyAtNConApp :: foreach (n :: Nat) (c :: Nat) (d :: Nat) (ts :: List Ty) -> shiftTyAtN n c (tConApp d ts) :~: tConApp d (shiftTysAtN n c ts)
shiftTyAtNConApp Zero _ _ _ = Refl
shiftTyAtNConApp (Succ n) c d ts = case shiftTyAtNConApp n c d ts of
    Refl -> shiftApplyTyArgs c (TCon d) (shiftTysAtN n c ts)

-- | The list action commutes with 'tConApp'.
actTyAtConApp :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (d :: Nat) (ts :: List Ty) -> actTyAt n c sl (tConApp d ts) :~: tConApp d (actTysAt n c sl ts)
actTyAtConApp n c SLNil d ts = shiftTyAtNConApp n c d ts
actTyAtConApp n c (SLCons k0 e0 rest) d ts =
    case actTyAtConApp n (Succ c) rest d ts of
        Refl -> substApplyTyArgs c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (TCon d) (actTysAt n (Succ c) rest ts)

-- | @shiftRArgAtN@ on a nominal argument.
shiftRArgAtNNom :: foreach (n :: Nat) (c :: Nat) (co :: Co) -> shiftRArgAtN n c (RANom co) :~: RANom (shiftCoAtN n c co)
shiftRArgAtNNom Zero _ _ = Refl
shiftRArgAtNNom (Succ n) c co = case shiftRArgAtNNom n c co of Refl -> Refl

-- | The list action on a nominal argument.
actRArgNom :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (co :: Co) -> actRArgAt n c sl (RANom co) :~: RANom (actCoAt n c sl co)
actRArgNom n c SLNil co = shiftRArgAtNNom n c co
actRArgNom n c (SLCons _ _ rest) co = case actRArgNom n (Succ c) rest co of Refl -> Refl

-- | @shiftCoAtN@ on a reflexivity coercion.
shiftCoAtNRefl :: foreach (n :: Nat) (c :: Nat) (t :: Ty) -> shiftCoAtN n c (CoRefl t) :~: CoRefl (shiftTyAtN n c t)
shiftCoAtNRefl Zero _ _ = Refl
shiftCoAtNRefl (Succ n) c t = case shiftCoAtNRefl n c t of Refl -> Refl

-- | The list action on a reflexivity coercion.
actCoRefl :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t :: Ty) -> actCoAt n c sl (CoRefl t) :~: CoRefl (actTyAt n c sl t)
actCoRefl n c SLNil t = shiftCoAtNRefl n c t
actCoRefl n c (SLCons _ _ rest) t = case actCoRefl n (Succ c) rest t of Refl -> Refl

-- | @shiftTyAtN@ fixes the closed type 'unitBody'.
shiftTyAtNUnit :: foreach (n :: Nat) (c :: Nat) -> shiftTyAtN n c unitBody :~: unitBody
shiftTyAtNUnit Zero _ = Refl
shiftTyAtNUnit (Succ n) c = case shiftTyAtNUnit n c of Refl -> Refl

-- | The list action fixes the closed type 'unitBody'.
actTyUnit :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actTyAt n c sl unitBody :~: unitBody
actTyUnit n c SLNil = shiftTyAtNUnit n c
actTyUnit n c (SLCons _ _ rest) = case actTyUnit n (Succ c) rest of Refl -> Refl
