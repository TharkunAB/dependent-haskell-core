{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | The parallel rewrite relation on erased terms (Eisenberg's thesis,
section 5.10.2) and its confluence. See Note [Parallel reduction].
-}
module DHCore.Dep.Par (
    Par (..),
    Pars (..),
    IsU (..),
    IsUs (..),
    parTarget (..),
    parTargets (..),
    parRefl (..),
    parRefls (..),
    ParStar (..),
    StarArgs (..),
    Join (..),
    JoinArgs (..),
    starTarget (..),
    starAppend (..),
    confluence (..),
    joinRefl (..),
    joinSym (..),
    joinTrans (..),
    joinStep (..),
    liftNode (..),
    liftCon (..),
    joinNode (..),
    joinConArgs (..),
    NodeJoin (..),
    nodeJoin (..),
    ConJoin (..),
    conJoin (..),
    joinNth (..),
    joinArgsRefl (..),
    joinApply (..),
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Untyped
import DHCore.Type (thick)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Parallel reduction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Progress needs consistency, as in Pico (Eisenberg's thesis, section 5.10):
a closed coercion relates compatible types. As in the thesis, the proof
uses a parallel rewrite relation 'Par' on erased terms (Figure 5.17): the
congruence rules for every form, and the parallel beta, match and unroll
rules. 'Par' is reflexive ('parRefl'), stable under shift ('parShift') and
under substitution in parallel ('parSubst', Lemma C.51).

The confluence proof uses the complete development 'dev' (Takahashi): every
reduction of a term reaches the development of the term ('triangle'). This
gives the local diamond lemma (Lemma C.54, 'diamond'), and confluence
follows by the strip lemma. A redex is a syntactic form, so 'dev' contracts
exactly the redexes that 'Par' can contract.

A former that is not a redex keeps its head under 'Par' ('nodeJoin',
'conJoin'), so joinable terms have the same head (Lemma C.72).
-}

-- | Parallel reduction. See Note [Parallel reduction].
type Par :: U -> U -> Type
data Par a b where
    PVar :: Par (UVar x) (UVar x)
    PLam :: Par b b' -> Par (ULam b) (ULam b')
    PApp :: Par f f' -> Par a a' -> Par (UApp f a) (UApp f' a')
    PCon :: Pars as as' -> Par (UCon d i as) (UCon d i as')
    PNode :: Pars as as' -> Par (UNode t d as) (UNode t d as')
    PBind :: Par b b' -> Par (UBind b) (UBind b')
    PCase :: Par s s' -> Pars alts alts' -> Par (UCase s alts) (UCase s' alts')
    PCaseR :: Par s s' -> Pars alts alts' -> Par (UCaseR s alts) (UCaseR s' alts')
    PFix :: Par b b' -> Par (UFix b) (UFix b')
    PBeta :: Par b b' -> Par a a' -> Par (UApp (ULam b) a) (substU Zero a' b')
    PMatch :: Pars as as' -> Pars alts alts' -> Par (UCase (UCon d i as) alts) (applyU (nthU alts' i) as')
    PMatchR ::
        Pars as as' ->
        Pars alts alts' ->
        Par (UCaseR (UCon d i as) alts) (UApp (applyU (nthU alts' i) as') (UNode Zero Zero []))
    PUnroll :: Par b b' -> Par (UFix b) (substU Zero (UFix b') b')

-- | 'Par' on each term of a list.
type Pars :: List U -> List U -> Type
data Pars as bs where
    PNil :: Pars [] []
    PCons :: Par a b -> Pars as bs -> Pars (a : as) (b : bs)

-- | A retained copy of an erased term.
type IsU :: U -> Type
data IsU u where
    IsU :: foreach (v :: U) -> IsU v

-- | A retained copy of an erased list of terms.
type IsUs :: List U -> Type
data IsUs us where
    IsUs :: foreach (vs :: List U) -> us :~: vs -> IsUs us

-- | The target of a reduction, from its source and derivation.
parTarget :: foreach (a :: U) -> Par a b -> IsU b
parTarget (UVar x) PVar = IsU (UVar x)
parTarget (ULam b) (PLam p) = case parTarget b p of
    IsU b' -> IsU (ULam b')
parTarget (UApp f a) p = targetApp f a p
parTarget (UCon d i as) (PCon ps) = case parTargets as ps of
    IsUs bs Refl -> IsU (UCon d i bs)
parTarget (UNode t d as) (PNode ps) = case parTargets as ps of
    IsUs bs Refl -> IsU (UNode t d bs)
parTarget (UBind b) (PBind p) = case parTarget b p of
    IsU b' -> IsU (UBind b')
parTarget (UCase s alts) p = targetCase s alts p
parTarget (UCaseR s alts) p = targetCaseR s alts p
parTarget (UFix b) (PFix p) = case parTarget b p of
    IsU b' -> IsU (UFix b')
parTarget (UFix b) (PUnroll p) = case parTarget b p of
    IsU b' -> IsU (substU Zero (UFix b') b')

-- | 'parTarget' for an application. A helper for each head, see 'triangleApp'.
targetApp :: foreach (f :: U) (a :: U) -> Par (UApp f a) b -> IsU b
targetApp (ULam b) a (PBeta pb pa) = case parTarget b pb of
    IsU b' -> case parTarget a pa of
        IsU a' -> IsU (substU Zero a' b')
targetApp (ULam b) a (PApp pf pa) = appTarget (ULam b) a pf pa
targetApp (UVar x) a (PApp pf pa) = appTarget (UVar x) a pf pa
targetApp (UApp g h) a (PApp pf pa) = appTarget (UApp g h) a pf pa
targetApp (UCon d i as) a (PApp pf pa) = appTarget (UCon d i as) a pf pa
targetApp (UNode t d as) a (PApp pf pa) = appTarget (UNode t d as) a pf pa
targetApp (UBind b) a (PApp pf pa) = appTarget (UBind b) a pf pa
targetApp (UCase s alts) a (PApp pf pa) = appTarget (UCase s alts) a pf pa
targetApp (UCaseR s alts) a (PApp pf pa) = appTarget (UCaseR s alts) a pf pa
targetApp (UFix b) a (PApp pf pa) = appTarget (UFix b) a pf pa

-- | The congruence case of 'targetApp'.
appTarget :: foreach (f :: U) (a :: U) -> Par f f' -> Par a a' -> IsU (UApp f' a')
appTarget f a pf pa = case parTarget f pf of
    IsU f' -> case parTarget a pa of
        IsU a' -> IsU (UApp f' a')

-- | 'parTarget' for a match.
targetCase :: foreach (s :: U) (alts :: List U) -> Par (UCase s alts) b -> IsU b
targetCase (UCon d i as) alts (PMatch pas palts) = case parTargets as pas of
    IsUs as' Refl -> case parTargets alts palts of
        IsUs alts' Refl -> IsU (applyU (nthU alts' i) as')
targetCase (UCon d i as) alts (PCase ps palts) = caseTarget (UCon d i as) alts ps palts
targetCase (UVar x) alts (PCase ps palts) = caseTarget (UVar x) alts ps palts
targetCase (ULam b) alts (PCase ps palts) = caseTarget (ULam b) alts ps palts
targetCase (UApp f a) alts (PCase ps palts) = caseTarget (UApp f a) alts ps palts
targetCase (UNode t d as) alts (PCase ps palts) = caseTarget (UNode t d as) alts ps palts
targetCase (UBind b) alts (PCase ps palts) = caseTarget (UBind b) alts ps palts
targetCase (UCase s' alts') alts (PCase ps palts) = caseTarget (UCase s' alts') alts ps palts
targetCase (UCaseR s' alts') alts (PCase ps palts) = caseTarget (UCaseR s' alts') alts ps palts
targetCase (UFix b) alts (PCase ps palts) = caseTarget (UFix b) alts ps palts

-- | The congruence case of 'targetCase'.
caseTarget :: foreach (s :: U) (alts :: List U) -> Par s s' -> Pars alts alts' -> IsU (UCase s' alts')
caseTarget s alts ps palts = case parTarget s ps of
    IsU s' -> case parTargets alts palts of
        IsUs alts' Refl -> IsU (UCase s' alts')

-- | 'parTarget' for a retained match.
targetCaseR :: foreach (s :: U) (alts :: List U) -> Par (UCaseR s alts) b -> IsU b
targetCaseR (UCon d i as) alts (PMatchR pas palts) = case parTargets as pas of
    IsUs as' Refl -> case parTargets alts palts of
        IsUs alts' Refl -> IsU (UApp (applyU (nthU alts' i) as') (UNode Zero Zero []))
targetCaseR (UCon d i as) alts (PCaseR ps palts) = caseRTarget (UCon d i as) alts ps palts
targetCaseR (UVar x) alts (PCaseR ps palts) = caseRTarget (UVar x) alts ps palts
targetCaseR (ULam b) alts (PCaseR ps palts) = caseRTarget (ULam b) alts ps palts
targetCaseR (UApp f a) alts (PCaseR ps palts) = caseRTarget (UApp f a) alts ps palts
targetCaseR (UNode t d as) alts (PCaseR ps palts) = caseRTarget (UNode t d as) alts ps palts
targetCaseR (UBind b) alts (PCaseR ps palts) = caseRTarget (UBind b) alts ps palts
targetCaseR (UCase s' alts') alts (PCaseR ps palts) = caseRTarget (UCase s' alts') alts ps palts
targetCaseR (UCaseR s' alts') alts (PCaseR ps palts) = caseRTarget (UCaseR s' alts') alts ps palts
targetCaseR (UFix b) alts (PCaseR ps palts) = caseRTarget (UFix b) alts ps palts

-- | The congruence case of 'targetCaseR'.
caseRTarget :: foreach (s :: U) (alts :: List U) -> Par s s' -> Pars alts alts' -> IsU (UCaseR s' alts')
caseRTarget s alts ps palts = case parTarget s ps of
    IsU s' -> case parTargets alts palts of
        IsUs alts' Refl -> IsU (UCaseR s' alts')

-- | 'parTarget' on a list.
parTargets :: foreach (as :: List U) -> Pars as bs -> IsUs bs
parTargets [] PNil = IsUs [] Refl
parTargets (a : as) (PCons p ps) = case parTarget a p of
    IsU b -> case parTargets as ps of
        IsUs bs Refl -> IsUs (b : bs) Refl

-- | Every term reduces to itself.
parRefl :: foreach (a :: U) -> Par a a
parRefl (UVar _) = PVar
parRefl (ULam b) = PLam (parRefl b)
parRefl (UApp f a) = PApp (parRefl f) (parRefl a)
parRefl (UCon _ _ as) = PCon (parRefls as)
parRefl (UNode _ _ as) = PNode (parRefls as)
parRefl (UBind b) = PBind (parRefl b)
parRefl (UCase s alts) = PCase (parRefl s) (parRefls alts)
parRefl (UCaseR s alts) = PCaseR (parRefl s) (parRefls alts)
parRefl (UFix b) = PFix (parRefl b)

-- | 'parRefl' on a list.
parRefls :: foreach (as :: List U) -> Pars as as
parRefls [] = PNil
parRefls (a : as) = PCons (parRefl a) (parRefls as)

-- | Reductions of a function and of its arguments.
parApply :: Par f f' -> Pars as as' -> Par (applyU f as) (applyU f' as')
parApply pf PNil = pf
parApply pf (PCons p ps) = parApply (PApp pf p) ps

-- | The reductions of a list at a position.
parNth :: Pars alts alts' -> foreach (i :: Nat) -> Par (nthU alts i) (nthU alts' i)
parNth PNil _ = PNode PNil
parNth (PCons p _) Zero = p
parNth (PCons _ ps) (Succ i) = parNth ps i

-- | A shift keeps a reduction.
parShift :: foreach (c :: Nat) (a :: U) -> Par a b -> Par (shiftU c a) (shiftU c b)
parShift _ (UVar _) PVar = PVar
parShift c (ULam b) (PLam p) = PLam (parShift (Succ c) b p)
parShift c (UApp f a) p = shiftApp c f a p
parShift c (UCon _ _ as) (PCon ps) = PCon (parShifts c as ps)
parShift c (UNode _ _ as) (PNode ps) = PNode (parShifts c as ps)
parShift c (UBind b) (PBind p) = PBind (parShift (Succ c) b p)
parShift c (UCase s alts) p = shiftCase c s alts p
parShift c (UCaseR s alts) p = shiftCaseR c s alts p
parShift c (UFix b) (PFix p) = PFix (parShift (Succ c) b p)
parShift c (UFix b) (PUnroll p) = case parTarget b p of
    IsU b' -> case shiftInstU Zero c LeZero (UFix b') b' of
        Refl -> PUnroll (parShift (Succ c) b p)

-- | 'parShift' for an application.
shiftApp :: foreach (c :: Nat) (f :: U) (a :: U) -> Par (UApp f a) b -> Par (shiftU c (UApp f a)) (shiftU c b)
shiftApp c (ULam b) a (PBeta pb pa) = case parTarget b pb of
    IsU b' -> case parTarget a pa of
        IsU a' -> case shiftInstU Zero c LeZero a' b' of
            Refl -> PBeta (parShift (Succ c) b pb) (parShift c a pa)
shiftApp c (ULam b) a (PApp pf pa) = PApp (parShift c (ULam b) pf) (parShift c a pa)
shiftApp c (UVar x) a (PApp pf pa) = PApp (parShift c (UVar x) pf) (parShift c a pa)
shiftApp c (UApp g h) a (PApp pf pa) = PApp (parShift c (UApp g h) pf) (parShift c a pa)
shiftApp c (UCon d i as) a (PApp pf pa) = PApp (parShift c (UCon d i as) pf) (parShift c a pa)
shiftApp c (UNode t d as) a (PApp pf pa) = PApp (parShift c (UNode t d as) pf) (parShift c a pa)
shiftApp c (UBind b) a (PApp pf pa) = PApp (parShift c (UBind b) pf) (parShift c a pa)
shiftApp c (UCase s alts) a (PApp pf pa) = PApp (parShift c (UCase s alts) pf) (parShift c a pa)
shiftApp c (UCaseR s alts) a (PApp pf pa) = PApp (parShift c (UCaseR s alts) pf) (parShift c a pa)
shiftApp c (UFix b) a (PApp pf pa) = PApp (parShift c (UFix b) pf) (parShift c a pa)

-- | 'parShift' for a match.
shiftCase :: foreach (c :: Nat) (s :: U) (alts :: List U) -> Par (UCase s alts) b -> Par (shiftU c (UCase s alts)) (shiftU c b)
shiftCase c (UCon d i as) alts (PMatch pas palts) = case parTargets as pas of
    IsUs as' Refl -> case parTargets alts palts of
        IsUs alts' Refl -> case shiftApplyU c (nthU alts' i) as' of
            Refl -> case shiftNthU c alts' i of
                Refl -> PMatch (parShifts c as pas) (parShifts c alts palts)
shiftCase c (UCon d i as) alts (PCase ps palts) = PCase (parShift c (UCon d i as) ps) (parShifts c alts palts)
shiftCase c (UVar x) alts (PCase ps palts) = PCase (parShift c (UVar x) ps) (parShifts c alts palts)
shiftCase c (ULam b) alts (PCase ps palts) = PCase (parShift c (ULam b) ps) (parShifts c alts palts)
shiftCase c (UApp f a) alts (PCase ps palts) = PCase (parShift c (UApp f a) ps) (parShifts c alts palts)
shiftCase c (UNode t d as) alts (PCase ps palts) = PCase (parShift c (UNode t d as) ps) (parShifts c alts palts)
shiftCase c (UBind b) alts (PCase ps palts) = PCase (parShift c (UBind b) ps) (parShifts c alts palts)
shiftCase c (UCase s' alts') alts (PCase ps palts) = PCase (parShift c (UCase s' alts') ps) (parShifts c alts palts)
shiftCase c (UCaseR s' alts') alts (PCase ps palts) = PCase (parShift c (UCaseR s' alts') ps) (parShifts c alts palts)
shiftCase c (UFix b) alts (PCase ps palts) = PCase (parShift c (UFix b) ps) (parShifts c alts palts)

-- | 'parShift' for a retained match.
shiftCaseR :: foreach (c :: Nat) (s :: U) (alts :: List U) -> Par (UCaseR s alts) b -> Par (shiftU c (UCaseR s alts)) (shiftU c b)
shiftCaseR c (UCon d i as) alts (PMatchR pas palts) = case parTargets as pas of
    IsUs as' Refl -> case parTargets alts palts of
        IsUs alts' Refl -> case shiftApplyU c (nthU alts' i) as' of
            Refl -> case shiftNthU c alts' i of
                Refl -> PMatchR (parShifts c as pas) (parShifts c alts palts)
shiftCaseR c (UCon d i as) alts (PCaseR ps palts) = PCaseR (parShift c (UCon d i as) ps) (parShifts c alts palts)
shiftCaseR c (UVar x) alts (PCaseR ps palts) = PCaseR (parShift c (UVar x) ps) (parShifts c alts palts)
shiftCaseR c (ULam b) alts (PCaseR ps palts) = PCaseR (parShift c (ULam b) ps) (parShifts c alts palts)
shiftCaseR c (UApp f a) alts (PCaseR ps palts) = PCaseR (parShift c (UApp f a) ps) (parShifts c alts palts)
shiftCaseR c (UNode t d as) alts (PCaseR ps palts) = PCaseR (parShift c (UNode t d as) ps) (parShifts c alts palts)
shiftCaseR c (UBind b) alts (PCaseR ps palts) = PCaseR (parShift c (UBind b) ps) (parShifts c alts palts)
shiftCaseR c (UCase s' alts') alts (PCaseR ps palts) = PCaseR (parShift c (UCase s' alts') ps) (parShifts c alts palts)
shiftCaseR c (UCaseR s' alts') alts (PCaseR ps palts) = PCaseR (parShift c (UCaseR s' alts') ps) (parShifts c alts palts)
shiftCaseR c (UFix b) alts (PCaseR ps palts) = PCaseR (parShift c (UFix b) ps) (parShifts c alts palts)

-- | 'parShift' on a list.
parShifts :: foreach (c :: Nat) (as :: List U) -> Pars as bs -> Pars (shiftUs c as) (shiftUs c bs)
parShifts _ [] PNil = PNil
parShifts c (a : as) (PCons p ps) = PCons (parShift c a p) (parShifts c as ps)

{- | Substitution in parallel (Lemma C.51 of the thesis): reductions of the
replacement and of the term give a reduction of the substitution.
-}
parSubst :: foreach (c :: Nat) (s :: U) -> Par s s' -> foreach (a :: U) -> Par a a' -> Par (substU c s a) (substU c s' a')
parSubst c s ps (UVar x) PVar = parVar s ps (thick c x)
parSubst c s ps (ULam b) (PLam p) = PLam (parSubst (Succ c) (shiftU Zero s) (parShift Zero s ps) b p)
parSubst c s ps (UApp f a) p = substApp c s ps f a p
parSubst c s ps (UCon _ _ as) (PCon pas) = PCon (parSubsts c s ps as pas)
parSubst c s ps (UNode _ _ as) (PNode pas) = PNode (parSubsts c s ps as pas)
parSubst c s ps (UBind b) (PBind p) = PBind (parSubst (Succ c) (shiftU Zero s) (parShift Zero s ps) b p)
parSubst c s ps (UCase s0 alts) p = substCase c s ps s0 alts p
parSubst c s ps (UCaseR s0 alts) p = substCaseR c s ps s0 alts p
parSubst c s ps (UFix b) (PFix p) = PFix (parSubst (Succ c) (shiftU Zero s) (parShift Zero s ps) b p)
parSubst c s ps (UFix b) (PUnroll p) = case parTarget s ps of
    IsU s' -> case parTarget b p of
        IsU b' -> case substSubstU Zero c LeZero s' (UFix b') b' of
            Refl -> PUnroll (parSubst (Succ c) (shiftU Zero s) (parShift Zero s ps) b p)

-- | The variable case of 'parSubst'.
parVar :: foreach (s :: U) -> Par s s' -> foreach (m :: Maybe Nat) -> Par (substVarU s m) (substVarU s' m)
parVar _ ps Nothing = ps
parVar _ _ (Just _) = PVar

-- | 'parSubst' for an application.
substApp ::
    foreach (c :: Nat) (s :: U) ->
    Par s s' ->
    foreach (f :: U) (a :: U) ->
    Par (UApp f a) b ->
    Par (substU c s (UApp f a)) (substU c s' b)
substApp c s ps (ULam b) a (PBeta pb pa) = case parTarget s ps of
    IsU s' -> case parTarget b pb of
        IsU b' -> case parTarget a pa of
            IsU a' -> case substSubstU Zero c LeZero s' a' b' of
                Refl -> PBeta (parSubst (Succ c) (shiftU Zero s) (parShift Zero s ps) b pb) (parSubst c s ps a pa)
substApp c s ps (ULam b) a (PApp pf pa) = PApp (parSubst c s ps (ULam b) pf) (parSubst c s ps a pa)
substApp c s ps (UVar x) a (PApp pf pa) = PApp (parSubst c s ps (UVar x) pf) (parSubst c s ps a pa)
substApp c s ps (UApp g h) a (PApp pf pa) = PApp (parSubst c s ps (UApp g h) pf) (parSubst c s ps a pa)
substApp c s ps (UCon d i as) a (PApp pf pa) = PApp (parSubst c s ps (UCon d i as) pf) (parSubst c s ps a pa)
substApp c s ps (UNode t d as) a (PApp pf pa) = PApp (parSubst c s ps (UNode t d as) pf) (parSubst c s ps a pa)
substApp c s ps (UBind b) a (PApp pf pa) = PApp (parSubst c s ps (UBind b) pf) (parSubst c s ps a pa)
substApp c s ps (UCase s0 alts) a (PApp pf pa) = PApp (parSubst c s ps (UCase s0 alts) pf) (parSubst c s ps a pa)
substApp c s ps (UCaseR s0 alts) a (PApp pf pa) = PApp (parSubst c s ps (UCaseR s0 alts) pf) (parSubst c s ps a pa)
substApp c s ps (UFix b) a (PApp pf pa) = PApp (parSubst c s ps (UFix b) pf) (parSubst c s ps a pa)

-- | 'parSubst' for a match.
substCase ::
    foreach (c :: Nat) (s :: U) ->
    Par s s' ->
    foreach (s0 :: U) (alts :: List U) ->
    Par (UCase s0 alts) b ->
    Par (substU c s (UCase s0 alts)) (substU c s' b)
substCase c s ps (UCon d i as) alts (PMatch pas palts) = case parTarget s ps of
    IsU s' -> case parTargets as pas of
        IsUs as' Refl -> case parTargets alts palts of
            IsUs alts' Refl -> case substApplyU c s' (nthU alts' i) as' of
                Refl -> case substNthU c s' alts' i of
                    Refl -> PMatch (parSubsts c s ps as pas) (parSubsts c s ps alts palts)
substCase c s ps (UCon d i as) alts (PCase p palts) = PCase (parSubst c s ps (UCon d i as) p) (parSubsts c s ps alts palts)
substCase c s ps (UVar x) alts (PCase p palts) = PCase (parSubst c s ps (UVar x) p) (parSubsts c s ps alts palts)
substCase c s ps (ULam b) alts (PCase p palts) = PCase (parSubst c s ps (ULam b) p) (parSubsts c s ps alts palts)
substCase c s ps (UApp f a) alts (PCase p palts) = PCase (parSubst c s ps (UApp f a) p) (parSubsts c s ps alts palts)
substCase c s ps (UNode t d as) alts (PCase p palts) = PCase (parSubst c s ps (UNode t d as) p) (parSubsts c s ps alts palts)
substCase c s ps (UBind b) alts (PCase p palts) = PCase (parSubst c s ps (UBind b) p) (parSubsts c s ps alts palts)
substCase c s ps (UCase s1 alts1) alts (PCase p palts) = PCase (parSubst c s ps (UCase s1 alts1) p) (parSubsts c s ps alts palts)
substCase c s ps (UCaseR s1 alts1) alts (PCase p palts) = PCase (parSubst c s ps (UCaseR s1 alts1) p) (parSubsts c s ps alts palts)
substCase c s ps (UFix b) alts (PCase p palts) = PCase (parSubst c s ps (UFix b) p) (parSubsts c s ps alts palts)

-- | 'parSubst' for a retained match.
substCaseR ::
    foreach (c :: Nat) (s :: U) ->
    Par s s' ->
    foreach (s0 :: U) (alts :: List U) ->
    Par (UCaseR s0 alts) b ->
    Par (substU c s (UCaseR s0 alts)) (substU c s' b)
substCaseR c s ps (UCon d i as) alts (PMatchR pas palts) = case parTarget s ps of
    IsU s' -> case parTargets as pas of
        IsUs as' Refl -> case parTargets alts palts of
            IsUs alts' Refl -> case substApplyU c s' (nthU alts' i) as' of
                Refl -> case substNthU c s' alts' i of
                    Refl -> PMatchR (parSubsts c s ps as pas) (parSubsts c s ps alts palts)
substCaseR c s ps (UCon d i as) alts (PCaseR p palts) = PCaseR (parSubst c s ps (UCon d i as) p) (parSubsts c s ps alts palts)
substCaseR c s ps (UVar x) alts (PCaseR p palts) = PCaseR (parSubst c s ps (UVar x) p) (parSubsts c s ps alts palts)
substCaseR c s ps (ULam b) alts (PCaseR p palts) = PCaseR (parSubst c s ps (ULam b) p) (parSubsts c s ps alts palts)
substCaseR c s ps (UApp f a) alts (PCaseR p palts) = PCaseR (parSubst c s ps (UApp f a) p) (parSubsts c s ps alts palts)
substCaseR c s ps (UNode t d as) alts (PCaseR p palts) = PCaseR (parSubst c s ps (UNode t d as) p) (parSubsts c s ps alts palts)
substCaseR c s ps (UBind b) alts (PCaseR p palts) = PCaseR (parSubst c s ps (UBind b) p) (parSubsts c s ps alts palts)
substCaseR c s ps (UCase s1 alts1) alts (PCaseR p palts) = PCaseR (parSubst c s ps (UCase s1 alts1) p) (parSubsts c s ps alts palts)
substCaseR c s ps (UCaseR s1 alts1) alts (PCaseR p palts) = PCaseR (parSubst c s ps (UCaseR s1 alts1) p) (parSubsts c s ps alts palts)
substCaseR c s ps (UFix b) alts (PCaseR p palts) = PCaseR (parSubst c s ps (UFix b) p) (parSubsts c s ps alts palts)

-- | 'parSubst' on a list.
parSubsts :: foreach (c :: Nat) (s :: U) -> Par s s' -> foreach (as :: List U) -> Pars as as' -> Pars (substUs c s as) (substUs c s' as')
parSubsts _ _ _ [] PNil = PNil
parSubsts c s ps (a : as) (PCons p pas) = PCons (parSubst c s ps a p) (parSubsts c s ps as pas)

-- | The complete development: every redex of the term, in parallel.
dev :: U -> U
dev (UVar x) = UVar x
dev (ULam b) = ULam (dev b)
dev (UApp f a) = devApp f (dev a)
dev (UCon d i as) = UCon d i (devs as)
dev (UNode t d as) = UNode t d (devs as)
dev (UBind b) = UBind (dev b)
dev (UCase s alts) = devCase s (devs alts)
dev (UCaseR s alts) = devCaseR s (devs alts)
dev (UFix b) = substU Zero (UFix (dev b)) (dev b)

-- | 'dev' of an application, with the development of the argument.
devApp :: U -> U -> U
devApp (ULam b) a' = substU Zero a' (dev b)
devApp (UVar x) a' = UApp (UVar x) a'
devApp (UApp f g) a' = UApp (dev (UApp f g)) a'
devApp (UCon d i as) a' = UApp (UCon d i (devs as)) a'
devApp (UNode t d as) a' = UApp (UNode t d (devs as)) a'
devApp (UBind b) a' = UApp (UBind (dev b)) a'
devApp (UCase s alts) a' = UApp (dev (UCase s alts)) a'
devApp (UCaseR s alts) a' = UApp (dev (UCaseR s alts)) a'
devApp (UFix b) a' = UApp (dev (UFix b)) a'

-- | 'dev' of a match, with the development of the alternatives.
devCase :: U -> List U -> U
devCase (UCon _ i as) alts' = applyU (nthU alts' i) (devs as)
devCase (UVar x) alts' = UCase (UVar x) alts'
devCase (ULam b) alts' = UCase (ULam (dev b)) alts'
devCase (UApp f a) alts' = UCase (dev (UApp f a)) alts'
devCase (UNode t d as) alts' = UCase (UNode t d (devs as)) alts'
devCase (UBind b) alts' = UCase (UBind (dev b)) alts'
devCase (UCase s alts) alts' = UCase (dev (UCase s alts)) alts'
devCase (UCaseR s alts) alts' = UCase (dev (UCaseR s alts)) alts'
devCase (UFix b) alts' = UCase (dev (UFix b)) alts'

-- | 'dev' of a retained match, with the development of the alternatives.
devCaseR :: U -> List U -> U
devCaseR (UCon _ i as) alts' = UApp (applyU (nthU alts' i) (devs as)) (UNode Zero Zero [])
devCaseR (UVar x) alts' = UCaseR (UVar x) alts'
devCaseR (ULam b) alts' = UCaseR (ULam (dev b)) alts'
devCaseR (UApp f a) alts' = UCaseR (dev (UApp f a)) alts'
devCaseR (UNode t d as) alts' = UCaseR (UNode t d (devs as)) alts'
devCaseR (UBind b) alts' = UCaseR (UBind (dev b)) alts'
devCaseR (UCase s alts) alts' = UCaseR (dev (UCase s alts)) alts'
devCaseR (UCaseR s alts) alts' = UCaseR (dev (UCaseR s alts)) alts'
devCaseR (UFix b) alts' = UCaseR (dev (UFix b)) alts'

-- | 'dev' on a list.
devs :: List U -> List U
devs [] = []
devs (a : as) = dev a : devs as

-- | The triangle property: a reduction reaches the complete development.
triangle :: foreach (a :: U) -> Par a b -> Par b (dev a)
triangle (UVar _) PVar = PVar
triangle (ULam b) (PLam p) = PLam (triangle b p)
triangle (UApp f a) p = triangleApp f a p
triangle (UCon _ _ as) (PCon ps) = PCon (triangles as ps)
triangle (UNode _ _ as) (PNode ps) = PNode (triangles as ps)
triangle (UBind b) (PBind p) = PBind (triangle b p)
triangle (UCase s alts) p = triangleCase s alts p
triangle (UCaseR s alts) p = triangleCaseR s alts p
triangle (UFix b) (PFix p) = PUnroll (triangle b p)
triangle (UFix b) (PUnroll p) = case parTarget b p of
    IsU b' -> parSubst Zero (UFix b') (PFix (triangle b p)) b' (triangle b p)

{- | 'triangle' for an application. The helper matches the head of the
application with one equation for each constructor: a dependent case on
the head does not compile with the impossible alternatives
(repros/DepMatchApp.hs).
-}
triangleApp :: foreach (f :: U) (a :: U) -> Par (UApp f a) b -> Par b (devApp f (dev a))
triangleApp (ULam b) a (PApp pf pa) = case pf of
    PLam pb -> PBeta (triangle b pb) (triangle a pa)
triangleApp (ULam b) a (PBeta pb pa) = case parTarget a pa of
    IsU a' -> case parTarget b pb of
        IsU b' -> parSubst Zero a' (triangle a pa) b' (triangle b pb)
triangleApp (UVar x) a (PApp pf pa) = PApp (triangle (UVar x) pf) (triangle a pa)
triangleApp (UApp g h) a (PApp pf pa) = PApp (triangle (UApp g h) pf) (triangle a pa)
triangleApp (UCon d i as) a (PApp pf pa) = PApp (triangle (UCon d i as) pf) (triangle a pa)
triangleApp (UNode t d as) a (PApp pf pa) = PApp (triangle (UNode t d as) pf) (triangle a pa)
triangleApp (UBind b) a (PApp pf pa) = PApp (triangle (UBind b) pf) (triangle a pa)
triangleApp (UCase s alts) a (PApp pf pa) = PApp (triangle (UCase s alts) pf) (triangle a pa)
triangleApp (UCaseR s alts) a (PApp pf pa) = PApp (triangle (UCaseR s alts) pf) (triangle a pa)
triangleApp (UFix b) a (PApp pf pa) = PApp (triangle (UFix b) pf) (triangle a pa)

-- | 'triangle' for a match.
triangleCase :: foreach (s :: U) (alts :: List U) -> Par (UCase s alts) b -> Par b (devCase s (devs alts))
triangleCase (UCon _ i as) alts (PCase ps palts) = case ps of
    PCon pas -> PMatch (triangles as pas) (triangles alts palts)
triangleCase (UCon _ i as) alts (PMatch pas palts) = parApply (parNth (triangles alts palts) i) (triangles as pas)
triangleCase (UVar x) alts (PCase ps palts) = PCase (triangle (UVar x) ps) (triangles alts palts)
triangleCase (ULam b) alts (PCase ps palts) = PCase (triangle (ULam b) ps) (triangles alts palts)
triangleCase (UApp f a) alts (PCase ps palts) = PCase (triangle (UApp f a) ps) (triangles alts palts)
triangleCase (UNode t d as) alts (PCase ps palts) = PCase (triangle (UNode t d as) ps) (triangles alts palts)
triangleCase (UBind b) alts (PCase ps palts) = PCase (triangle (UBind b) ps) (triangles alts palts)
triangleCase (UCase s0 alts0) alts (PCase ps palts) = PCase (triangle (UCase s0 alts0) ps) (triangles alts palts)
triangleCase (UCaseR s0 alts0) alts (PCase ps palts) = PCase (triangle (UCaseR s0 alts0) ps) (triangles alts palts)
triangleCase (UFix b) alts (PCase ps palts) = PCase (triangle (UFix b) ps) (triangles alts palts)

-- | 'triangle' for a retained match.
triangleCaseR :: foreach (s :: U) (alts :: List U) -> Par (UCaseR s alts) b -> Par b (devCaseR s (devs alts))
triangleCaseR (UCon _ i as) alts (PCaseR ps palts) = case ps of
    PCon pas -> PMatchR (triangles as pas) (triangles alts palts)
triangleCaseR (UCon _ i as) alts (PMatchR pas palts) = PApp (parApply (parNth (triangles alts palts) i) (triangles as pas)) (PNode PNil)
triangleCaseR (UVar x) alts (PCaseR ps palts) = PCaseR (triangle (UVar x) ps) (triangles alts palts)
triangleCaseR (ULam b) alts (PCaseR ps palts) = PCaseR (triangle (ULam b) ps) (triangles alts palts)
triangleCaseR (UApp f a) alts (PCaseR ps palts) = PCaseR (triangle (UApp f a) ps) (triangles alts palts)
triangleCaseR (UNode t d as) alts (PCaseR ps palts) = PCaseR (triangle (UNode t d as) ps) (triangles alts palts)
triangleCaseR (UBind b) alts (PCaseR ps palts) = PCaseR (triangle (UBind b) ps) (triangles alts palts)
triangleCaseR (UCase s0 alts0) alts (PCaseR ps palts) = PCaseR (triangle (UCase s0 alts0) ps) (triangles alts palts)
triangleCaseR (UCaseR s0 alts0) alts (PCaseR ps palts) = PCaseR (triangle (UCaseR s0 alts0) ps) (triangles alts palts)
triangleCaseR (UFix b) alts (PCaseR ps palts) = PCaseR (triangle (UFix b) ps) (triangles alts palts)

-- | 'triangle' on a list.
triangles :: foreach (as :: List U) -> Pars as bs -> Pars bs (devs as)
triangles [] PNil = PNil
triangles (a : as) (PCons p ps) = PCons (triangle a p) (triangles as ps)

-- | Many reduction steps.
type ParStar :: U -> U -> Type
data ParStar a b where
    PSNone :: ParStar a a
    PSMore :: Par a b -> ParStar b c -> ParStar a c

-- | Many reduction steps of each term of a list.
type StarArgs :: List U -> List U -> Type
data StarArgs as bs where
    SANil :: StarArgs [] []
    SACons :: ParStar a b -> StarArgs as bs -> StarArgs (a : as) (b : bs)

-- | Two terms with a common reduct.
type Join :: U -> U -> Type
data Join a b where
    Join :: ParStar a u -> ParStar b u -> Join a b

-- | Two lists with a common reduct, term by term.
type JoinArgs :: List U -> List U -> Type
data JoinArgs as bs where
    JANil :: JoinArgs [] []
    JACons :: Join a b -> JoinArgs as bs -> JoinArgs (a : as) (b : bs)

-- | The target of many steps.
starTarget :: foreach (a :: U) -> ParStar a b -> IsU b
starTarget a PSNone = IsU a
starTarget a (PSMore p rest) = case parTarget a p of
    IsU b -> starTarget b rest

-- | Steps, then more steps.
starAppend :: ParStar a b -> ParStar b c -> ParStar a c
starAppend PSNone s = s
starAppend (PSMore p rest) s = PSMore p (starAppend rest s)

-- | The result of 'strip'.
type Strip :: U -> U -> Type
data Strip b c where
    Strip :: ParStar b d -> Par c d -> Strip b c

-- | One step against many steps (the strip lemma).
strip :: foreach (a :: U) -> Par a b -> ParStar a c -> Strip b c
strip _ p PSNone = Strip PSNone p
strip a p (PSMore q rest) = case parTarget a q of
    IsU a1 -> case strip a1 (triangle a q) rest of
        Strip s r -> Strip (PSMore (triangle a p) s) r

-- | Confluence: two sequences of steps from a term meet.
confluence :: foreach (a :: U) -> ParStar a b -> ParStar a c -> Join b c
confluence _ PSNone q = Join q PSNone
confluence a (PSMore p rest) q = case parTarget a p of
    IsU a1 -> case strip a p q of
        Strip s r -> case confluence a1 rest s of
            Join x y -> Join x (PSMore r y)

-- | Every term joins itself.
joinRefl :: Join a a
joinRefl = Join PSNone PSNone

-- | Joinability is symmetric.
joinSym :: Join a b -> Join b a
joinSym (Join x y) = Join y x

-- | Joinability is transitive, by confluence at the middle term.
joinTrans :: foreach (b :: U) -> Join a b -> Join b c -> Join a c
joinTrans b (Join x y) (Join z w) = case confluence b y z of
    Join p q -> Join (starAppend x p) (starAppend w q)

-- | A term joins its reduct.
joinStep :: Par a b -> Join a b
joinStep p = Join (PSMore p PSNone) PSNone

-- | Steps of the arguments of a former.
liftNode :: foreach (t :: Nat) (d :: Nat) (as :: List U) -> StarArgs as bs -> ParStar (UNode t d as) (UNode t d bs)
liftNode _ _ [] SANil = PSNone
liftNode t d (a : as) (SACons s ss) = case starTarget a s of
    IsU b -> starAppend (nodeHead t d as s) (consNode b (liftNode t d as ss))

-- | Steps of the first argument of a former.
nodeHead :: foreach (t :: Nat) (d :: Nat) (as :: List U) -> ParStar a b -> ParStar (UNode t d (a : as)) (UNode t d (b : as))
nodeHead _ _ _ PSNone = PSNone
nodeHead t d as (PSMore p rest) = PSMore (PNode (PCons p (parRefls as))) (nodeHead t d as rest)

-- | Steps of the tail of the arguments of a former, with the same head.
consNode :: foreach (b :: U) -> ParStar (UNode t d as) (UNode t d bs) -> ParStar (UNode t d (b : as)) (UNode t d (b : bs))
consNode _ PSNone = PSNone
consNode b (PSMore p rest) = case p of
    PNode ps -> PSMore (PNode (PCons (parRefl b) ps)) (consNode b rest)

-- | Steps of the arguments of a constructor.
liftCon :: foreach (d :: Nat) (i :: Nat) (as :: List U) -> StarArgs as bs -> ParStar (UCon d i as) (UCon d i bs)
liftCon _ _ [] SANil = PSNone
liftCon d i (a : as) (SACons s ss) = case starTarget a s of
    IsU b -> starAppend (conHead d i as s) (consCon b (liftCon d i as ss))

-- | Steps of the first argument of a constructor.
conHead :: foreach (d :: Nat) (i :: Nat) (as :: List U) -> ParStar a b -> ParStar (UCon d i (a : as)) (UCon d i (b : as))
conHead _ _ _ PSNone = PSNone
conHead d i as (PSMore p rest) = PSMore (PCon (PCons p (parRefls as))) (conHead d i as rest)

-- | Steps of the tail of the arguments of a constructor.
consCon :: foreach (b :: U) -> ParStar (UCon d i as) (UCon d i bs) -> ParStar (UCon d i (b : as)) (UCon d i (b : bs))
consCon _ PSNone = PSNone
consCon b (PSMore p rest) = case p of
    PCon ps -> PSMore (PCon (PCons (parRefl b) ps)) (consCon b rest)

-- | Joinable arguments give a joinable former.
joinNode :: foreach (t :: Nat) (d :: Nat) (as :: List U) (bs :: List U) -> JoinArgs as bs -> Join (UNode t d as) (UNode t d bs)
joinNode t d as bs ja = case splitJoin as bs ja of
    SplitJoin sa sb -> Join (liftNode t d as sa) (liftNode t d bs sb)

-- | Joinable arguments give a joinable constructor.
joinConArgs :: foreach (d :: Nat) (i :: Nat) (as :: List U) (bs :: List U) -> JoinArgs as bs -> Join (UCon d i as) (UCon d i bs)
joinConArgs d i as bs ja = case splitJoin as bs ja of
    SplitJoin sa sb -> Join (liftCon d i as sa) (liftCon d i bs sb)

-- | The common reducts of joinable lists, term by term.
data SplitJoin (as :: List U) (bs :: List U) where
    SplitJoin :: StarArgs as us -> StarArgs bs us -> SplitJoin as bs

-- | See 'SplitJoin'.
splitJoin :: foreach (as :: List U) (bs :: List U) -> JoinArgs as bs -> SplitJoin as bs
splitJoin [] [] JANil = SplitJoin SANil SANil
splitJoin (_ : as) (_ : bs) (JACons (Join x y) ja) = case splitJoin as bs ja of
    SplitJoin sa sb -> SplitJoin (SACons x sa) (SACons y sb)
splitJoin [] (_ : _) ja = case ja of {}
splitJoin (_ : _) [] ja = case ja of {}

-- | Every list joins itself.
joinArgsRefl :: foreach (as :: List U) -> JoinArgs as as
joinArgsRefl [] = JANil
joinArgsRefl (_ : as) = JACons joinRefl (joinArgsRefl as)

-- | Steps from a former keep its head.
data FromNode (t :: Nat) (d :: Nat) (as :: List U) (u :: U) where
    FromNode :: StarArgs as bs -> FromNode t d as (UNode t d bs)

-- | See 'FromNode'.
fromNode :: foreach (as :: List U) -> ParStar (UNode t d as) u -> FromNode t d as u
fromNode as PSNone = FromNode (starArgsRefl as)
fromNode as (PSMore (PNode ps) rest) = case parTargets as ps of
    IsUs bs Refl -> case fromNode bs rest of
        FromNode ss -> FromNode (starArgsCons ps ss)

-- | No steps of each term.
starArgsRefl :: foreach (as :: List U) -> StarArgs as as
starArgsRefl [] = SANil
starArgsRefl (_ : as) = SACons PSNone (starArgsRefl as)

-- | One step of each term, then more steps.
starArgsCons :: Pars as bs -> StarArgs bs cs -> StarArgs as cs
starArgsCons PNil SANil = SANil
starArgsCons (PCons p ps) (SACons s ss) = SACons (PSMore p s) (starArgsCons ps ss)

-- | The result of 'nodeJoin'.
data NodeJoin (t1 :: Nat) (d1 :: Nat) (as :: List U) (b :: U) where
    NodeJoin :: JoinArgs as bs -> NodeJoin t d as (UNode t d bs)

{- | Two joinable formers have the same tag and datatype, with joinable
arguments.
-}
nodeJoin :: foreach (as :: List U) (bs :: List U) -> Join (UNode t1 d1 as) (UNode t2 d2 bs) -> NodeJoin t1 d1 as (UNode t2 d2 bs)
nodeJoin as bs (Join x y) = case fromNode as x of
    FromNode sa -> case fromNode bs y of
        FromNode sb -> NodeJoin (meetArgs sa sb)

-- | Two lists with a common reduct are joinable term by term.
meetArgs :: StarArgs as us -> StarArgs bs us -> JoinArgs as bs
meetArgs SANil SANil = JANil
meetArgs (SACons x sa) (SACons y sb) = JACons (Join x y) (meetArgs sa sb)

-- | Steps from a constructor keep its head.
data FromCon (d :: Nat) (i :: Nat) (as :: List U) (u :: U) where
    FromCon :: StarArgs as bs -> FromCon d i as (UCon d i bs)

-- | See 'FromCon'.
fromCon :: foreach (as :: List U) -> ParStar (UCon d i as) u -> FromCon d i as u
fromCon as PSNone = FromCon (starArgsRefl as)
fromCon as (PSMore (PCon ps) rest) = case parTargets as ps of
    IsUs bs Refl -> case fromCon bs rest of
        FromCon ss -> FromCon (starArgsCons ps ss)

-- | The result of 'conJoin'.
data ConJoin (d1 :: Nat) (i1 :: Nat) (as :: List U) (b :: U) where
    ConJoin :: JoinArgs as bs -> ConJoin d i as (UCon d i bs)

{- | Two joinable constructors are the same constructor, with joinable
arguments (Lemma C.72 of the thesis).
-}
conJoin :: foreach (as :: List U) (bs :: List U) -> Join (UCon d1 i1 as) (UCon d2 i2 bs) -> ConJoin d1 i1 as (UCon d2 i2 bs)
conJoin as bs (Join x y) = case fromCon as x of
    FromCon sa -> case fromCon bs y of
        FromCon sb -> ConJoin (meetArgs sa sb)

-- | The terms at a position of two joinable lists are joinable.
joinNth :: JoinArgs as bs -> foreach (k :: Nat) -> Join (nthU as k) (nthU bs k)
joinNth JANil _ = joinRefl
joinNth (JACons j _) Zero = j
joinNth (JACons _ ja) (Succ k) = joinNth ja k

-- | Joinable arguments of an application give a joinable application.
joinApply :: foreach (f :: U) (as :: List U) (bs :: List U) -> JoinArgs as bs -> Join (applyU f as) (applyU f bs)
joinApply _ [] [] JANil = joinRefl
joinApply f (a : as) (_ : bs) (JACons (Join x y) ja) = case starTarget a x of
    IsU u -> case joinApply (UApp f u) as bs ja of
        Join p q -> Join (starAppend (applyStar f as x) p) (starAppend (applyStar f bs y) q)
joinApply _ [] (_ : _) ja = case ja of {}
joinApply _ (_ : _) [] ja = case ja of {}

-- | Steps of the first argument of an application to many arguments.
applyStar :: foreach (f :: U) (as :: List U) -> ParStar a b -> ParStar (applyU (UApp f a) as) (applyU (UApp f b) as)
applyStar _ _ PSNone = PSNone
applyStar f as (PSMore p rest) = PSMore (parApply (PApp (parRefl f) p) (parRefls as)) (applyStar f as rest)
