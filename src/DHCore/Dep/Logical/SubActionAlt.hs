{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Alternative commutations of the list action]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The lemmas here continue Note [Helper commutations of the list action] in
"DHCore.Dep.Logical.SubActionHelp". They are the helper commutations that the
closed fundamental theorem of "DHCore.Dep.Logical.NbE" uses and that
"DHCore.Dep.Logical.SubActionHelp", "DHCore.Dep.Logical.SubActionCon" and
"DHCore.Dep.Logical.SubstCompose" do not have. Each lemma is the closed lemma
in the second column at a general target length @n@:

  actTyAtGAltTy        closeTAtGAltTy
  actTyAtAltTy         closeTAtAltTy
  actTyAtSubstParamsD  closeTAtSubstParamsD
  actArgsAtTyArgs      closeArgsAtTyArgs
  actTysAtRevTys       closeTsAtRevTys
  actArgsAtConsTy      closeArgsAtConsTy
  actArgsAtConsCo      closeArgsAtConsCo
  actTyAtFreshZero     closeFreshTyZero
  actEAtBranchAt       closeBranchAt
  sameLenActFieldPis   sameLenCloseFieldPis

'actSlotPisAt' and 'actFieldPisAt' are the functions @closeSlotPisAt@ and
@closeFieldPisAt@ of NbE at a general target length. The act form of
@closeTAtReflect@ is 'actTyReflect' in "DHCore.Dep.Logical.SubstCompose".

The step for 'SLCons' is the closed step. The nil clause is the commutation
of @n@ shifts at cutoff @c@ with the helper ('shiftTyAtNGAltTy' and the
other @shift...AtN...@ lemmas). It is proved by induction on @n@ from the
one-shift law of the helper: 'shiftGAltTy', 'shiftAltTy', 'shiftParamsDTy',
'shiftTyArgs', 'shiftRevTys' and 'freshShiftTy'.

'actTyAtGAltTy', 'actTyAtAltTy' and 'actTyAtSubstParamsD' need a typed list,
as 'actTyAtInstTy' does. The substitution laws of these helpers need the
canonical expression of the replacement ('hitCanonC'). The target length is
then @lenEntries gt@.
-}
module DHCore.Dep.Logical.SubActionAlt (
    shiftSlotPisAtN (..),
    actSlotPisAt (..),
    shiftFieldPisAtN (..),
    actFieldPisAt (..),
    sameLenShiftFieldPis (..),
    sameLenShiftFieldPisAtN (..),
    sameLenActFieldPis (..),
    shiftTyAtNGAltTy (..),
    actTyAtGAltTy (..),
    shiftTyAtNAltTy (..),
    actTyAtAltTy (..),
    shiftTyAtNSubstParamsD (..),
    actTyAtSubstParamsD (..),
    shiftArgsAtNTyArgs (..),
    actArgsAtTyArgs (..),
    shiftTysAtNRevTys (..),
    actTysAtRevTys (..),
    actArgsAtConsTy (..),
    actArgsAtConsCo (..),
    shiftTyAtNFreshZero (..),
    actTyAtFreshZero (..),
    actEAtBranchAt (..),
) where

import DHCore.Dep.Fresh (FreshTy (..), freshShiftTy, freshShiftedRepl, freshSubstTy)
import DHCore.Dep.Logical.NbE (SameLenTy (..), SubList (..), lenEntries (..), sameLenSubstFieldPis (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Logical.SubActionCon (actEsAtCons (..), actEsAtNil (..))
import DHCore.Dep.Logical.Subst (SubOk (..))
import DHCore.Dep.Logical.SubstCompose (hitCanonC (..), shiftCanonN (..))
import DHCore.Dep.Meta (substAltTy (..), substGAltTy (..))
import DHCore.Dep.Params (shiftParamsDTy (..), shiftTyArgs (..), substParamsDUTy (..), substTyArgs (..))
import DHCore.Dep.PrimCase (branchAt (..))
import DHCore.Dep.Reflect (shiftCohEvidence (..))
import DHCore.Dep.Sig (Sig, Slot, galtTy (..), shiftFieldPis (..), shiftSlotPis (..), substFieldPis (..), substSlotPis (..))
import DHCore.Dep.StepLemmas (shiftRevTys (..), substRevTys (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing (Entry (..))
import DHCore.Dep.Weaken (shiftAltTy (..), shiftGAltTy (..))
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (ltZeroSucc)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Shift the field multiplicities of a constructor telescope @n@ times at cutoff @c@.
shiftSlotPisAtN :: Nat -> Nat -> List Slot -> List Ty -> List Ty
shiftSlotPisAtN Zero _ _ pis = pis
shiftSlotPisAtN (Succ n) c slots pis = shiftSlotPis c slots (shiftSlotPisAtN n c slots pis)

-- | The list action on the field multiplicities of a constructor telescope, with target length @n@.
actSlotPisAt :: Nat -> Nat -> SubList -> List Slot -> List Ty -> List Ty
actSlotPisAt n c SLNil slots pis = shiftSlotPisAtN n c slots pis
actSlotPisAt n c (SLCons k0 e0 rest) slots pis =
    substSlotPis c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) slots (actSlotPisAt n (Succ c) rest slots pis)

-- | Shift the field multiplicities of an all-field constructor @n@ times at cutoff @c@.
shiftFieldPisAtN :: Nat -> Nat -> List Ty -> List Ty
shiftFieldPisAtN Zero _ pis = pis
shiftFieldPisAtN (Succ n) c pis = shiftFieldPis c (shiftFieldPisAtN n c pis)

-- | The list action on the field multiplicities of an all-field constructor, with target length @n@.
actFieldPisAt :: Nat -> Nat -> SubList -> List Ty -> List Ty
actFieldPisAt n c SLNil pis = shiftFieldPisAtN n c pis
actFieldPisAt n c (SLCons k0 e0 rest) pis =
    substFieldPis c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (actFieldPisAt n (Succ c) rest pis)

-- | 'shiftFieldPis' keeps 'SameLenTy'.
sameLenShiftFieldPis ::
    foreach (c :: Nat) (pis :: List Ty) (fs :: List Ty) ->
    SameLenTy pis fs ->
    SameLenTy (shiftFieldPis c pis) fs
sameLenShiftFieldPis _ [] [] SLTyNil = SLTyNil
sameLenShiftFieldPis c (_ : pis) (_ : fs) (SLTyCons rest) = SLTyCons (sameLenShiftFieldPis (Succ c) pis fs rest)

-- | @n@ shifts keep 'SameLenTy'.
sameLenShiftFieldPisAtN ::
    foreach (n :: Nat) (c :: Nat) (pis :: List Ty) (fs :: List Ty) ->
    SameLenTy pis fs ->
    SameLenTy (shiftFieldPisAtN n c pis) fs
sameLenShiftFieldPisAtN Zero _ _ _ slen = slen
sameLenShiftFieldPisAtN (Succ n) c pis fs slen =
    sameLenShiftFieldPis c (shiftFieldPisAtN n c pis) fs (sameLenShiftFieldPisAtN n c pis fs slen)

-- | The list action keeps 'SameLenTy'.
sameLenActFieldPis ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (pis :: List Ty) (fs :: List Ty) ->
    SameLenTy pis fs ->
    SameLenTy (actFieldPisAt n c sl pis) fs
sameLenActFieldPis n c SLNil pis fs slen = sameLenShiftFieldPisAtN n c pis fs slen
sameLenActFieldPis n c (SLCons k0 e0 rest) pis fs slen =
    sameLenSubstFieldPis c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (actFieldPisAt n (Succ c) rest pis) fs (sameLenActFieldPis n (Succ c) rest pis fs slen)

-- | @n@ shifts commute with 'galtTy' at a reversed environment of types.
shiftTyAtNGAltTy ::
    foreach (n :: Nat) (c :: Nat) (slots :: List Slot) (pis :: List Ty) (ts :: List Ty) (r :: Ty) ->
    shiftTyAtN n c (galtTy slots pis (tyArgs (revTys ts)) r)
        :~: galtTy slots (shiftSlotPisAtN n c slots pis) (tyArgs (revTys (shiftTysAtN n c ts))) (shiftTyAtN n c r)
shiftTyAtNGAltTy Zero _ _ _ _ _ = Refl
shiftTyAtNGAltTy (Succ n) c slots pis ts r = case shiftTyAtNGAltTy n c slots pis ts r of
    Refl -> case shiftGAltTy c slots (shiftSlotPisAtN n c slots pis) (revTys (shiftTysAtN n c ts)) (shiftTyAtN n c r) of
        Refl -> case shiftRevTys c (shiftTysAtN n c ts) of
            Refl -> Refl

-- | The list action commutes with 'galtTy' at a reversed environment of types, for a typed list.
actTyAtGAltTy ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (c :: Nat) (sl :: SubList) (slots :: List Slot) (pis :: List Ty) (ts :: List Ty) (r :: Ty) ->
    SubOk sig gt sl g ->
    actTyAt (lenEntries gt) c sl (galtTy slots pis (tyArgs (revTys ts)) r)
        :~: galtTy slots (actSlotPisAt (lenEntries gt) c sl slots pis) (tyArgs (revTys (actTysAt (lenEntries gt) c sl ts))) (actTyAt (lenEntries gt) c sl r)
actTyAtGAltTy _ gt [] c SLNil slots pis ts r SONil = shiftTyAtNGAltTy (lenEntries gt) c slots pis ts r
actTyAtGAltTy sig gt (_ : g) c (SLCons k0 e0 rest) slots pis ts r (SOCons so hit _) =
    case actTyAtGAltTy sig gt g (Succ c) rest slots pis ts r so of
        Refl ->
            case substGAltTy
                c
                (shiftRArgN c k0)
                (shiftEN c e0)
                (shiftCanonN c e0 (hitCanonC sig hit))
                slots
                (actSlotPisAt (lenEntries gt) (Succ c) rest slots pis)
                (revTys (actTysAt (lenEntries gt) (Succ c) rest ts))
                (actTyAt (lenEntries gt) (Succ c) rest r) of
                Refl -> case substRevTys c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (actTysAt (lenEntries gt) (Succ c) rest ts) of
                    Refl -> Refl

-- | @n@ shifts commute with 'altTy'.
shiftTyAtNAltTy ::
    forall d j.
    foreach (n :: Nat) (c :: Nat) (pis :: List Ty) (fs :: List Ty) (env :: List Arg) (i :: Ty) (ts :: List Ty) (r :: Ty) (acc :: List Ty) ->
    shiftTyAtN n c (altTy pis fs env i d j ts r acc)
        :~: altTy (shiftFieldPisAtN n c pis) fs (shiftArgsAtN n c env) (shiftTyAtN n c i) d j (shiftTysAtN n c ts) (shiftTyAtN n c r) (shiftTysAtN n c acc)
shiftTyAtNAltTy Zero _ _ _ _ _ _ _ _ = Refl
shiftTyAtNAltTy (Succ n) c pis fs env i ts r acc = case shiftTyAtNAltTy @d @j n c pis fs env i ts r acc of
    Refl ->
        shiftAltTy @d @j
            c
            (shiftFieldPisAtN n c pis)
            fs
            (shiftArgsAtN n c env)
            (shiftTyAtN n c i)
            (shiftTysAtN n c ts)
            (shiftTyAtN n c r)
            (shiftTysAtN n c acc)

-- | The list action commutes with 'altTy', for a typed list.
actTyAtAltTy ::
    forall d j.
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (c :: Nat) (sl :: SubList) (pis :: List Ty) (fs :: List Ty) (env :: List Arg) (i :: Ty) (ts :: List Ty) (r :: Ty) (acc :: List Ty) ->
    SubOk sig gt sl g ->
    actTyAt (lenEntries gt) c sl (altTy pis fs env i d j ts r acc)
        :~: altTy
                (actFieldPisAt (lenEntries gt) c sl pis)
                fs
                (actArgsAt (lenEntries gt) c sl env)
                (actTyAt (lenEntries gt) c sl i)
                d
                j
                (actTysAt (lenEntries gt) c sl ts)
                (actTyAt (lenEntries gt) c sl r)
                (actTysAt (lenEntries gt) c sl acc)
actTyAtAltTy _ gt [] c SLNil pis fs env i ts r acc SONil = shiftTyAtNAltTy @d @j (lenEntries gt) c pis fs env i ts r acc
actTyAtAltTy sig gt (_ : g) c (SLCons k0 e0 rest) pis fs env i ts r acc (SOCons so hit _) =
    case actTyAtAltTy @d @j sig gt g (Succ c) rest pis fs env i ts r acc so of
        Refl ->
            substAltTy @d @j
                c
                (shiftRArgN c k0)
                (shiftEN c e0)
                (shiftCanonN c e0 (hitCanonC sig hit))
                (actFieldPisAt (lenEntries gt) (Succ c) rest pis)
                fs
                (actArgsAt (lenEntries gt) (Succ c) rest env)
                (actTyAt (lenEntries gt) (Succ c) rest i)
                (actTysAt (lenEntries gt) (Succ c) rest ts)
                (actTyAt (lenEntries gt) (Succ c) rest r)
                (actTysAt (lenEntries gt) (Succ c) rest acc)

-- | @n@ shifts commute with 'substParamsD' at depth zero.
shiftTyAtNSubstParamsD ::
    foreach (n :: Nat) (c :: Nat) (env :: List Arg) (f :: Ty) ->
    shiftTyAtN n c (substParamsD Zero env f) :~: substParamsD Zero (shiftArgsAtN n c env) f
shiftTyAtNSubstParamsD Zero _ _ _ = Refl
shiftTyAtNSubstParamsD (Succ n) c env f = case shiftTyAtNSubstParamsD n c env f of
    Refl -> shiftParamsDTy Zero c (shiftArgsAtN n c env) f

-- | The list action commutes with 'substParamsD' at depth zero, for a typed list.
actTyAtSubstParamsD ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (c :: Nat) (sl :: SubList) (env :: List Arg) (f :: Ty) ->
    SubOk sig gt sl g ->
    actTyAt (lenEntries gt) c sl (substParamsD Zero env f) :~: substParamsD Zero (actArgsAt (lenEntries gt) c sl env) f
actTyAtSubstParamsD _ gt [] c SLNil env f SONil = shiftTyAtNSubstParamsD (lenEntries gt) c env f
actTyAtSubstParamsD sig gt (_ : g) c (SLCons k0 e0 rest) env f (SOCons so hit _) =
    case actTyAtSubstParamsD sig gt g (Succ c) rest env f so of
        Refl -> substParamsDUTy Zero c (shiftRArgN c k0) (shiftEN c e0) (shiftCanonN c e0 (hitCanonC sig hit)) (actArgsAt (lenEntries gt) (Succ c) rest env) f

-- | @n@ shifts commute with 'tyArgs'.
shiftArgsAtNTyArgs :: foreach (n :: Nat) (c :: Nat) (ts :: List Ty) -> shiftArgsAtN n c (tyArgs ts) :~: tyArgs (shiftTysAtN n c ts)
shiftArgsAtNTyArgs Zero _ _ = Refl
shiftArgsAtNTyArgs (Succ n) c ts = case shiftArgsAtNTyArgs n c ts of
    Refl -> shiftTyArgs c (shiftTysAtN n c ts)

-- | The list action commutes with 'tyArgs'.
actArgsAtTyArgs :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (ts :: List Ty) -> actArgsAt n c sl (tyArgs ts) :~: tyArgs (actTysAt n c sl ts)
actArgsAtTyArgs n c SLNil ts = shiftArgsAtNTyArgs n c ts
actArgsAtTyArgs n c (SLCons k0 e0 rest) ts = case actArgsAtTyArgs n (Succ c) rest ts of
    Refl -> substTyArgs c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (actTysAt n (Succ c) rest ts)

-- | @n@ shifts commute with 'revTys'.
shiftTysAtNRevTys :: foreach (n :: Nat) (c :: Nat) (ts :: List Ty) -> shiftTysAtN n c (revTys ts) :~: revTys (shiftTysAtN n c ts)
shiftTysAtNRevTys Zero _ _ = Refl
shiftTysAtNRevTys (Succ n) c ts = case shiftTysAtNRevTys n c ts of
    Refl -> shiftRevTys c (shiftTysAtN n c ts)

-- | The list action commutes with 'revTys'.
actTysAtRevTys :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (ts :: List Ty) -> actTysAt n c sl (revTys ts) :~: revTys (actTysAt n c sl ts)
actTysAtRevTys n c SLNil ts = shiftTysAtNRevTys n c ts
actTysAtRevTys n c (SLCons k0 e0 rest) ts = case actTysAtRevTys n (Succ c) rest ts of
    Refl -> substRevTys c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (actTysAt n (Succ c) rest ts)

-- | The list action commutes with a type entry at the head of an environment.
actArgsAtConsTy :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (t :: Ty) (env :: List Arg) -> actArgsAt n c sl (ArgTy t : env) :~: ArgTy (actTyAt n c sl t) : actArgsAt n c sl env
actArgsAtConsTy Zero _ SLNil _ _ = Refl
actArgsAtConsTy (Succ n) c SLNil t env = case actArgsAtConsTy n c SLNil t env of Refl -> Refl
actArgsAtConsTy n c (SLCons _ _ rest) t env = case actArgsAtConsTy n (Succ c) rest t env of Refl -> Refl

-- | The list action commutes with a coercion entry at the head of an environment.
actArgsAtConsCo :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (co :: Co) (env :: List Arg) -> actArgsAt n c sl (ArgCo co : env) :~: ArgCo (actCoAt n c sl co) : actArgsAt n c sl env
actArgsAtConsCo Zero _ SLNil _ _ = Refl
actArgsAtConsCo (Succ n) c SLNil co env = case actArgsAtConsCo n c SLNil co env of Refl -> Refl
actArgsAtConsCo n c (SLCons _ _ rest) co env = case actArgsAtConsCo n (Succ c) rest co env of Refl -> Refl

-- | @n@ shifts above the variable 'Zero' keep a type fresh in it.
shiftTyAtNFreshZero :: foreach (n :: Nat) (c :: Nat) (b :: Ty) -> FreshTy Zero b -> FreshTy Zero (shiftTyAtN n (Succ c) b)
shiftTyAtNFreshZero Zero _ _ fr = fr
shiftTyAtNFreshZero (Succ n) c b fr = freshShiftTy (Succ c) (shiftTyAtNFreshZero n c b fr)

-- | The list action above the variable 'Zero' keeps a type fresh in it.
actTyAtFreshZero :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (b :: Ty) -> FreshTy Zero b -> FreshTy Zero (actTyAt n (Succ c) sl b)
actTyAtFreshZero n c SLNil b fr = shiftTyAtNFreshZero n c b fr
actTyAtFreshZero n c (SLCons k0 e0 rest) b fr =
    case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of
        Refl ->
            freshSubstTy
                (Succ c)
                (actTyAt n (Succ (Succ c)) rest b)
                ltZeroSucc
                (freshShiftedRepl (cohEvidence (shiftRArgN c k0) (shiftEN c e0)))
                (actTyAtFreshZero n (Succ c) rest b fr)

-- | The list action commutes with 'branchAt' on expressions.
actEAtBranchAt ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (idx :: Maybe Nat) (arms :: List Expr) (def :: Expr) ->
    actEAt n c sl (branchAt idx arms def) :~: branchAt idx (actEsAt n c sl arms) (actEAt n c sl def)
actEAtBranchAt _ _ _ Nothing _ _ = Refl
actEAtBranchAt n c sl (Just _) [] _ = case actEsAtNil n c sl of Refl -> Refl
actEAtBranchAt n c sl (Just Zero) (a : as) _ = case actEsAtCons n c sl a as of Refl -> Refl
actEAtBranchAt n c sl (Just (Succ k)) (a : as) def = case actEsAtCons n c sl a as of
    Refl -> actEAtBranchAt n c sl (Just k) as def
