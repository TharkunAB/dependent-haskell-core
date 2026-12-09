{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Helper commutations of the list action]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The lemmas here continue Note [Constructor commutations of the list action] in
"DHCore.Dep.Logical.SubActionCon" for the helper functions @tConApp@,
@instTm@ and @instTy@ of "DHCore.Dep.Syntax". Each is the lemma of the same
name in the closed form of "DHCore.Dep.Logical.NbE" at a general target
length. The step for 'SLCons' is the closed step. The nil clause is the
commutation of @n@ shifts at cutoff @c@ with the helper. It is proved by
induction on @n@ from the one-shift laws 'shiftApplyTyArgs' and
'shiftInstTy', and from 'shiftCohEvidence'.

'actTyAtInstTy' needs a typed list. The step moves the type argument under
the replacement, and this needs the canonical expression of the replacement
('hitCanonC'). The target length is then @lenEntries gt@.
-}
module DHCore.Dep.Logical.SubActionHelp (
    shiftTyAtNConApp (..),
    shiftTyAtNInstTm (..),
    shiftTyAtNInstTy (..),
    actTyAtConApp (..),
    actTyAtInstTm (..),
    actTyAtInstTy (..),
    shiftTyAtNRetFun (..),
    shiftTyAtNLower (..),
    shiftTyAtNInstCo (..),
    shiftTyAtNInstRCo (..),
    actTyAtRetFun (..),
    actTyAtLower (..),
    actTyAtInstCo (..),
    actTyAtInstRCo (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Lemmas
import DHCore.Dep.Logical.NbE (SubList (..), lenEntries (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Logical.Subst
import DHCore.Dep.Logical.SubstCompose (hitCanonC (..), shiftCanonN (..))
import DHCore.Dep.Params (shiftUnreflect (..), substUnreflect (..))
import DHCore.Dep.Reflect (shiftCohEvidence (..))
import DHCore.Dep.Retained
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.StepLemmas (shiftApplyTyArgs (..), substApplyTyArgs (..), substReflect (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing (Entry (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | @n@ shifts commute with 'tConApp'.
shiftTyAtNConApp :: foreach (n :: Nat) (c :: Nat) (d :: Nat) (ts :: List Ty) -> shiftTyAtN n c (tConApp d ts) :~: tConApp d (shiftTysAtN n c ts)
shiftTyAtNConApp Zero _ _ _ = Refl
shiftTyAtNConApp (Succ n) c d ts = case shiftTyAtNConApp n c d ts of
    Refl -> shiftApplyTyArgs c (TCon d) (shiftTysAtN n c ts)

-- | @n@ shifts commute with 'instTm'.
shiftTyAtNInstTm :: foreach (n :: Nat) (c :: Nat) (b :: Ty) (e :: Expr) -> shiftTyAtN n c (instTm b e) :~: instTm (shiftTyAtN n (Succ c) b) (shiftEAtN n c e)
shiftTyAtNInstTm Zero _ _ _ = Refl
shiftTyAtNInstTm (Succ n) c b e = case shiftTyAtNInstTm n c b e of
    Refl -> case shiftCohEvidence c (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (shiftEAtN n c e) of
        Refl -> shiftInstTy Zero c LEZero (cohEvidence (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (shiftEAtN n c e)) (shiftTyAtN n (Succ c) b)

-- | @n@ shifts commute with 'instTy'.
shiftTyAtNInstTy :: foreach (n :: Nat) (c :: Nat) (b :: Ty) (t :: Ty) -> shiftTyAtN n c (instTy b t) :~: instTy (shiftTyAtN n (Succ c) b) (shiftTyAtN n c t)
shiftTyAtNInstTy Zero _ _ _ = Refl
shiftTyAtNInstTy (Succ n) c b t = case shiftTyAtNInstTy n c b t of
    Refl -> case shiftCohEvidence c (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect (shiftTyAtN n c t)) of
        Refl -> case shiftUnreflect c (shiftTyAtN n c t) of
            Refl -> shiftInstTy Zero c LEZero (cohEvidence (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect (shiftTyAtN n c t))) (shiftTyAtN n (Succ c) b)

-- | The list action commutes with 'tConApp'.
actTyAtConApp :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (d :: Nat) (ts :: List Ty) -> actTyAt n c sl (tConApp d ts) :~: tConApp d (actTysAt n c sl ts)
actTyAtConApp n c SLNil d ts = shiftTyAtNConApp n c d ts
actTyAtConApp n c (SLCons k0 e0 rest) d ts =
    case actTyAtConApp n (Succ c) rest d ts of
        Refl -> substApplyTyArgs c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (TCon d) (actTysAt n (Succ c) rest ts)

-- | The list action commutes with 'instTm'.
actTyAtInstTm :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (b :: Ty) (e :: Expr) -> actTyAt n c sl (instTm b e) :~: instTm (actTyAt n (Succ c) sl b) (actEAt n c sl e)
actTyAtInstTm n c SLNil b e = shiftTyAtNInstTm n c b e
actTyAtInstTm n c (SLCons k0 e0 rest) b e =
    case actTyAtInstTm n (Succ c) rest b e of
        Refl ->
            case substSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (termRepl (actEAt n (Succ c) rest e)) (actTyAt n (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of
                    Refl -> case substReflect c (shiftRArgN c k0) (shiftEN c e0) (actEAt n (Succ c) rest e) of
                        Refl -> Refl

-- | The list action commutes with 'instTy', for a typed list.
actTyAtInstTy ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (c :: Nat) (sl :: SubList) (b :: Ty) (t :: Ty) ->
    SubOk sig gt sl g ->
    actTyAt (lenEntries gt) c sl (instTy b t) :~: instTy (actTyAt (lenEntries gt) (Succ c) sl b) (actTyAt (lenEntries gt) c sl t)
actTyAtInstTy _ gt [] c SLNil b t SONil = shiftTyAtNInstTy (lenEntries gt) c b t
actTyAtInstTy sig gt (_ : g) c (SLCons k0 e0 rest) b t (SOCons so hit _) =
    case actTyAtInstTy sig gt g (Succ c) rest b t so of
        Refl ->
            case substSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (typeRepl (actTyAt (lenEntries gt) (Succ c) rest t)) (actTyAt (lenEntries gt) (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of
                    Refl -> case substReflect c (shiftRArgN c k0) (shiftEN c e0) (unreflect (actTyAt (lenEntries gt) (Succ c) rest t)) of
                        Refl -> case substUnreflect c (shiftRArgN c k0) (shiftEN c e0) (actTyAt (lenEntries gt) (Succ c) rest t) (shiftCanonN c e0 (hitCanonC sig hit)) of
                            Refl -> Refl

-- | @n@ shifts commute with 'mkRetFun'.
shiftTyAtNRetFun :: foreach (n :: Nat) (c :: Nat) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) -> shiftTyAtN n c (mkRetFun tm vis mp a b) :~: mkRetFun tm vis (shiftTyAtN n c mp) (shiftTyAtN n c a) (shiftTyAtN n (Succ c) b)
shiftTyAtNRetFun Zero _ _ _ _ _ _ = Refl
shiftTyAtNRetFun (Succ n) c tm vis mp a b = case shiftTyAtNRetFun n c tm vis mp a b of
    Refl -> shiftRetFun c tm vis (shiftTyAtN n c mp) (shiftTyAtN n c a) (shiftTyAtN n (Succ c) b)

-- | @n@ shifts commute with 'lowerTy'.
shiftTyAtNLower :: foreach (n :: Nat) (c :: Nat) (b :: Ty) -> shiftTyAtN n c (lowerTy b) :~: lowerTy (shiftTyAtN n (Succ c) b)
shiftTyAtNLower Zero _ _ = Refl
shiftTyAtNLower (Succ n) c b = case shiftTyAtNLower n c b of
    Refl -> shiftInstTy Zero c LEZero (coerRepl (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (shiftTyAtN n (Succ c) b)

-- | @n@ shifts commute with 'instCo'.
shiftTyAtNInstCo :: foreach (n :: Nat) (c :: Nat) (b :: Ty) (k :: Co) -> shiftTyAtN n c (instCo b k) :~: instCo (shiftTyAtN n (Succ c) b) (shiftCoAtN n c k)
shiftTyAtNInstCo Zero _ _ _ = Refl
shiftTyAtNInstCo (Succ n) c b k = case shiftTyAtNInstCo n c b k of
    Refl -> shiftInstTy Zero c LEZero (coerRepl (shiftCoAtN n c k)) (shiftTyAtN n (Succ c) b)

-- | @n@ shifts commute with 'instRCo'.
shiftTyAtNInstRCo :: foreach (n :: Nat) (c :: Nat) (b :: Ty) (r :: RCo) -> shiftTyAtN n c (instRCo b r) :~: instRCo (shiftTyAtN n (Succ c) b) (shiftRCoAtN n c r)
shiftTyAtNInstRCo Zero _ _ _ = Refl
shiftTyAtNInstRCo (Succ n) c b r = case shiftTyAtNInstRCo n c b r of
    Refl -> shiftInstTy Zero c LEZero (repRepl (shiftRCoAtN n c r)) (shiftTyAtN n (Succ c) b)

-- | The list action commutes with 'mkRetFun'.
actTyAtRetFun :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) -> actTyAt n c sl (mkRetFun tm vis mp a b) :~: mkRetFun tm vis (actTyAt n c sl mp) (actTyAt n c sl a) (actTyAt n (Succ c) sl b)
actTyAtRetFun n c SLNil tm vis mp a b = shiftTyAtNRetFun n c tm vis mp a b
actTyAtRetFun n c (SLCons k0 e0 rest) tm vis mp a b =
    case actTyAtRetFun n (Succ c) rest tm vis mp a b of
        Refl -> case substRetFun c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) tm vis (actTyAt n (Succ c) rest mp) (actTyAt n (Succ c) rest a) (actTyAt n (Succ (Succ c)) rest b) of
            Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

-- | The list action commutes with 'lowerTy'.
actTyAtLower :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (b :: Ty) -> actTyAt n c sl (lowerTy b) :~: lowerTy (actTyAt n (Succ c) sl b)
actTyAtLower n c SLNil b = shiftTyAtNLower n c b
actTyAtLower n c (SLCons k0 e0 rest) b =
    case actTyAtLower n (Succ c) rest b of
        Refl ->
            case substSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (coerRepl (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (actTyAt n (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

-- | The list action commutes with 'instCo'.
actTyAtInstCo :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (b :: Ty) (co :: Co) -> actTyAt n c sl (instCo b co) :~: instCo (actTyAt n (Succ c) sl b) (actCoAt n c sl co)
actTyAtInstCo n c SLNil b co = shiftTyAtNInstCo n c b co
actTyAtInstCo n c (SLCons k0 e0 rest) b co =
    case actTyAtInstCo n (Succ c) rest b co of
        Refl ->
            case substSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (coerRepl (actCoAt n (Succ c) rest co)) (actTyAt n (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

-- | The list action commutes with 'instRCo'.
actTyAtInstRCo :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (b :: Ty) (rco :: RCo) -> actTyAt n c sl (instRCo b rco) :~: instRCo (actTyAt n (Succ c) sl b) (actRCoAt n c sl rco)
actTyAtInstRCo n c SLNil b rco = shiftTyAtNInstRCo n c b rco
actTyAtInstRCo n c (SLCons k0 e0 rest) b rco =
    case actTyAtInstRCo n (Succ c) rest b rco of
        Refl ->
            case substSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (repRepl (actRCoAt n (Succ c) rest rco)) (actTyAt n (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl
