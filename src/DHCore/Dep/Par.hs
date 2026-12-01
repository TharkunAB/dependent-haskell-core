{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | The parallel rewrite relation on erased terms (Eisenberg's thesis,
section 5.10.2), extended with parallel newtype unfolding, and its
confluence. See Note [Parallel reduction].
-}
module DHCore.Dep.Par (
    NewDefs,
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
    liftBind (..),
    joinNode (..),
    joinConArgs (..),
    joinBind (..),
    joinShift (..),
    joinArgsShift (..),
    joinSubst (..),
    NodeJoin (..),
    nodeJoinSucc (..),
    nodeJoinData (..),
    nodeJoinDataSucc (..),
    BindJoin (..),
    bindJoin (..),
    ConJoin (..),
    conJoin (..),
    joinNth (..),
    joinArgsRefl (..),
    joinApply (..),
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Ends (nthMay (..))
import DHCore.Dep.Sig (Lookup (..), lookupUnique)
import DHCore.Dep.Untyped
import DHCore.Type (thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Parallel reduction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Progress needs consistency, as in Pico (Eisenberg's thesis, section 5.10):
a closed coercion relates compatible types. As in the thesis, the proof
uses a parallel rewrite relation 'Par' on erased terms (Figure 5.17): the
congruence rules for every form, the parallel beta, match and unroll rules,
and parallel newtype unfolding ('PNew').

The parameter @defs :: NewDefs@ holds @Just body@ at each newtype index and
@Nothing@ at each algebraic datatype index. 'PNew' unfolds @UNode Zero d as@
to @substParamsU as' body@ in one parallel step. Because 'dev' unfolds one
layer of every newtype redex in parallel without recursing into @body@, it
terminates unconditionally even for recursive newtypes and satisfies the
triangle property ('triangle'). Confluence follows by the strip lemma with
no fuel bound.

A non-newtype former (any @UNode (Succ t) d as@, or @UNode Zero d as@ with
@Lookup defs d Nothing@) and every constructor @UCon d i as@ keep their
head under 'Par' ('nodeJoinSucc', 'nodeJoinData', 'conJoin'), so joinable
non-newtype terms have the same head (Lemma C.72).
-}

-- | Erased newtype bodies by declaration index: @Nothing@ for algebraic datatypes.
type NewDefs = List (Maybe U)

-- | Parallel reduction. See Note [Parallel reduction].
type Par :: NewDefs -> U -> U -> Type
data Par defs a b where
    PVar :: Par defs (UVar x) (UVar x)
    PLam :: Par defs b b' -> Par defs (ULam b) (ULam b')
    PApp :: Par defs f f' -> Par defs a a' -> Par defs (UApp f a) (UApp f' a')
    PCon :: Pars defs as as' -> Par defs (UCon d i as) (UCon d i as')
    PNode :: Pars defs as as' -> Par defs (UNode t d as) (UNode t d as')
    PNew :: Lookup defs d (Just body) -> Pars defs as as' -> Par defs (UNode Zero d as) (substParamsU as' body)
    PBind :: Par defs b b' -> Par defs (UBind b) (UBind b')
    PCase :: Par defs s s' -> Pars defs alts alts' -> Par defs (UCase s alts) (UCase s' alts')
    PCaseR :: Par defs s s' -> Pars defs alts alts' -> Par defs (UCaseR s alts) (UCaseR s' alts')
    PFix :: Par defs b b' -> Par defs (UFix b) (UFix b')
    PBeta :: Par defs b b' -> Par defs a a' -> Par defs (UApp (ULam b) a) (substU Zero a' b')
    PMatch :: Pars defs as as' -> Pars defs alts alts' -> Par defs (UCase (UCon d i as) alts) (applyU (nthU alts' i) as')
    PMatchR ::
        Pars defs as as' ->
        Pars defs alts alts' ->
        Par defs (UCaseR (UCon d i as) alts) (UApp (applyU (nthU alts' i) as') (UNode Zero Zero []))
    PUnroll :: Par defs b b' -> Par defs (UFix b) (substU Zero (UFix b') b')

-- | 'Par' on each term of a list.
type Pars :: NewDefs -> List U -> List U -> Type
data Pars defs as bs where
    PNil :: Pars defs [] []
    PCons :: Par defs a b -> Pars defs as bs -> Pars defs (a : as) (b : bs)

-- | A retained copy of an erased term.
type IsU :: U -> Type
data IsU u where
    IsU :: foreach (v :: U) -> IsU v

-- | A retained copy of an erased list of terms.
type IsUs :: List U -> Type
data IsUs us where
    IsUs :: foreach (vs :: List U) -> us :~: vs -> IsUs us

-- | Look up a newtype body as a retained erased term.
lookupDefU :: foreach (defs :: NewDefs) -> Lookup defs d (Just body) -> IsU body
lookupDefU (Just body : _) Here = IsU body
lookupDefU (_ : defs) (There l) = lookupDefU defs l
lookupDefU [] l = case l of {}

-- | The position of a lookup agrees with 'nthMay'.
lookupNthMay :: Lookup xs k x -> nthMay xs k :~: Just x
lookupNthMay Here = Refl
lookupNthMay (There l) = case lookupNthMay l of
    Refl -> Refl

-- | The target of a reduction, from its source and derivation.
parTarget :: foreach (defs :: NewDefs) (a :: U) -> Par defs a b -> IsU b
parTarget _ (UVar x) PVar = IsU (UVar x)
parTarget defs (ULam b) (PLam p) = case parTarget defs b p of
    IsU b' -> IsU (ULam b')
parTarget defs (UApp f a) p = targetApp defs f a p
parTarget defs (UCon d i as) (PCon ps) = case parTargets defs as ps of
    IsUs bs Refl -> IsU (UCon d i bs)
parTarget defs (UNode t d as) (PNode ps) = case parTargets defs as ps of
    IsUs bs Refl -> IsU (UNode t d bs)
parTarget defs (UNode Zero _ as) (PNew l ps) = case lookupDefU defs l of
    IsU body -> case parTargets defs as ps of
        IsUs as' Refl -> IsU (substParamsU as' body)
parTarget defs (UBind b) (PBind p) = case parTarget defs b p of
    IsU b' -> IsU (UBind b')
parTarget defs (UCase s alts) p = targetCase defs s alts p
parTarget defs (UCaseR s alts) p = targetCaseR defs s alts p
parTarget defs (UFix b) (PFix p) = case parTarget defs b p of
    IsU b' -> IsU (UFix b')
parTarget defs (UFix b) (PUnroll p) = case parTarget defs b p of
    IsU b' -> IsU (substU Zero (UFix b') b')

-- | 'parTarget' for an application. A helper for each head, see 'triangleApp'.
targetApp :: foreach (defs :: NewDefs) (f :: U) (a :: U) -> Par defs (UApp f a) b -> IsU b
targetApp defs (ULam b) a (PBeta pb pa) = case parTarget defs b pb of
    IsU b' -> case parTarget defs a pa of
        IsU a' -> IsU (substU Zero a' b')
targetApp defs (ULam b) a (PApp pf pa) = appTarget defs (ULam b) a pf pa
targetApp defs (UVar x) a (PApp pf pa) = appTarget defs (UVar x) a pf pa
targetApp defs (UApp g h) a (PApp pf pa) = appTarget defs (UApp g h) a pf pa
targetApp defs (UCon d i as) a (PApp pf pa) = appTarget defs (UCon d i as) a pf pa
targetApp defs (UNode t d as) a (PApp pf pa) = appTarget defs (UNode t d as) a pf pa
targetApp defs (UBind b) a (PApp pf pa) = appTarget defs (UBind b) a pf pa
targetApp defs (UCase s alts) a (PApp pf pa) = appTarget defs (UCase s alts) a pf pa
targetApp defs (UCaseR s alts) a (PApp pf pa) = appTarget defs (UCaseR s alts) a pf pa
targetApp defs (UFix b) a (PApp pf pa) = appTarget defs (UFix b) a pf pa

-- | The congruence case of 'targetApp'.
appTarget :: foreach (defs :: NewDefs) (f :: U) (a :: U) -> Par defs f f' -> Par defs a a' -> IsU (UApp f' a')
appTarget defs f a pf pa = case parTarget defs f pf of
    IsU f' -> case parTarget defs a pa of
        IsU a' -> IsU (UApp f' a')

-- | 'parTarget' for a match.
targetCase :: foreach (defs :: NewDefs) (s :: U) (alts :: List U) -> Par defs (UCase s alts) b -> IsU b
targetCase defs (UCon d i as) alts (PMatch pas palts) = case parTargets defs as pas of
    IsUs as' Refl -> case parTargets defs alts palts of
        IsUs alts' Refl -> IsU (applyU (nthU alts' i) as')
targetCase defs (UCon d i as) alts (PCase ps palts) = caseTarget defs (UCon d i as) alts ps palts
targetCase defs (UVar x) alts (PCase ps palts) = caseTarget defs (UVar x) alts ps palts
targetCase defs (ULam b) alts (PCase ps palts) = caseTarget defs (ULam b) alts ps palts
targetCase defs (UApp f a) alts (PCase ps palts) = caseTarget defs (UApp f a) alts ps palts
targetCase defs (UNode t d as) alts (PCase ps palts) = caseTarget defs (UNode t d as) alts ps palts
targetCase defs (UBind b) alts (PCase ps palts) = caseTarget defs (UBind b) alts ps palts
targetCase defs (UCase s' alts') alts (PCase ps palts) = caseTarget defs (UCase s' alts') alts ps palts
targetCase defs (UCaseR s' alts') alts (PCase ps palts) = caseTarget defs (UCaseR s' alts') alts ps palts
targetCase defs (UFix b) alts (PCase ps palts) = caseTarget defs (UFix b) alts ps palts

-- | The congruence case of 'targetCase'.
caseTarget :: foreach (defs :: NewDefs) (s :: U) (alts :: List U) -> Par defs s s' -> Pars defs alts alts' -> IsU (UCase s' alts')
caseTarget defs s alts ps palts = case parTarget defs s ps of
    IsU s' -> case parTargets defs alts palts of
        IsUs alts' Refl -> IsU (UCase s' alts')

-- | 'parTarget' for a retained match.
targetCaseR :: foreach (defs :: NewDefs) (s :: U) (alts :: List U) -> Par defs (UCaseR s alts) b -> IsU b
targetCaseR defs (UCon d i as) alts (PMatchR pas palts) = case parTargets defs as pas of
    IsUs as' Refl -> case parTargets defs alts palts of
        IsUs alts' Refl -> IsU (UApp (applyU (nthU alts' i) as') (UNode Zero Zero []))
targetCaseR defs (UCon d i as) alts (PCaseR ps palts) = caseRTarget defs (UCon d i as) alts ps palts
targetCaseR defs (UVar x) alts (PCaseR ps palts) = caseRTarget defs (UVar x) alts ps palts
targetCaseR defs (ULam b) alts (PCaseR ps palts) = caseRTarget defs (ULam b) alts ps palts
targetCaseR defs (UApp f a) alts (PCaseR ps palts) = caseRTarget defs (UApp f a) alts ps palts
targetCaseR defs (UNode t d as) alts (PCaseR ps palts) = caseRTarget defs (UNode t d as) alts ps palts
targetCaseR defs (UBind b) alts (PCaseR ps palts) = caseRTarget defs (UBind b) alts ps palts
targetCaseR defs (UCase s' alts') alts (PCaseR ps palts) = caseRTarget defs (UCase s' alts') alts ps palts
targetCaseR defs (UCaseR s' alts') alts (PCaseR ps palts) = caseRTarget defs (UCaseR s' alts') alts ps palts
targetCaseR defs (UFix b) alts (PCaseR ps palts) = caseRTarget defs (UFix b) alts ps palts

-- | The congruence case of 'targetCaseR'.
caseRTarget :: foreach (defs :: NewDefs) (s :: U) (alts :: List U) -> Par defs s s' -> Pars defs alts alts' -> IsU (UCaseR s' alts')
caseRTarget defs s alts ps palts = case parTarget defs s ps of
    IsU s' -> case parTargets defs alts palts of
        IsUs alts' Refl -> IsU (UCaseR s' alts')

-- | 'parTarget' on a list.
parTargets :: foreach (defs :: NewDefs) (as :: List U) -> Pars defs as bs -> IsUs bs
parTargets _ [] PNil = IsUs [] Refl
parTargets defs (a : as) (PCons p ps) = case parTarget defs a p of
    IsU b -> case parTargets defs as ps of
        IsUs bs Refl -> IsUs (b : bs) Refl

-- | Every term reduces to itself.
parRefl :: foreach (a :: U) -> Par defs a a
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
parRefls :: foreach (as :: List U) -> Pars defs as as
parRefls [] = PNil
parRefls (a : as) = PCons (parRefl a) (parRefls as)

-- | Reductions of a function and of its arguments.
parApply :: Par defs f f' -> Pars defs as as' -> Par defs (applyU f as) (applyU f' as')
parApply pf PNil = pf
parApply pf (PCons p ps) = parApply (PApp pf p) ps

-- | The reductions of a list at a position.
parNth :: Pars defs alts alts' -> foreach (i :: Nat) -> Par defs (nthU alts i) (nthU alts' i)
parNth PNil _ = PNode PNil
parNth (PCons p _) Zero = p
parNth (PCons _ ps) (Succ i) = parNth ps i

-- | A shift keeps a reduction.
parShift :: foreach (defs :: NewDefs) (c :: Nat) (a :: U) -> Par defs a b -> Par defs (shiftU c a) (shiftU c b)
parShift _ _ (UVar _) PVar = PVar
parShift defs c (ULam b) (PLam p) = PLam (parShift defs (Succ c) b p)
parShift defs c (UApp f a) p = shiftApp defs c f a p
parShift defs c (UCon _ _ as) (PCon ps) = PCon (parShifts defs c as ps)
parShift defs c (UNode _ _ as) (PNode ps) = PNode (parShifts defs c as ps)
parShift defs c (UNode Zero _ as) (PNew l ps) = case lookupDefU defs l of
    IsU body -> case parTargets defs as ps of
        IsUs as' Refl -> case shiftParamsU c as' body of
            Refl -> PNew l (parShifts defs c as ps)
parShift defs c (UBind b) (PBind p) = PBind (parShift defs (Succ c) b p)
parShift defs c (UCase s alts) p = shiftCase defs c s alts p
parShift defs c (UCaseR s alts) p = shiftCaseR defs c s alts p
parShift defs c (UFix b) (PFix p) = PFix (parShift defs (Succ c) b p)
parShift defs c (UFix b) (PUnroll p) = case parTarget defs b p of
    IsU b' -> case shiftInstU Zero c LeZero (UFix b') b' of
        Refl -> PUnroll (parShift defs (Succ c) b p)

-- | 'parShift' for an application.
shiftApp :: foreach (defs :: NewDefs) (c :: Nat) (f :: U) (a :: U) -> Par defs (UApp f a) b -> Par defs (shiftU c (UApp f a)) (shiftU c b)
shiftApp defs c (ULam b) a (PBeta pb pa) = case parTarget defs b pb of
    IsU b' -> case parTarget defs a pa of
        IsU a' -> case shiftInstU Zero c LeZero a' b' of
            Refl -> PBeta (parShift defs (Succ c) b pb) (parShift defs c a pa)
shiftApp defs c (ULam b) a (PApp pf pa) = PApp (parShift defs c (ULam b) pf) (parShift defs c a pa)
shiftApp defs c (UVar x) a (PApp pf pa) = PApp (parShift defs c (UVar x) pf) (parShift defs c a pa)
shiftApp defs c (UApp g h) a (PApp pf pa) = PApp (parShift defs c (UApp g h) pf) (parShift defs c a pa)
shiftApp defs c (UCon d i as) a (PApp pf pa) = PApp (parShift defs c (UCon d i as) pf) (parShift defs c a pa)
shiftApp defs c (UNode t d as) a (PApp pf pa) = PApp (parShift defs c (UNode t d as) pf) (parShift defs c a pa)
shiftApp defs c (UBind b) a (PApp pf pa) = PApp (parShift defs c (UBind b) pf) (parShift defs c a pa)
shiftApp defs c (UCase s alts) a (PApp pf pa) = PApp (parShift defs c (UCase s alts) pf) (parShift defs c a pa)
shiftApp defs c (UCaseR s alts) a (PApp pf pa) = PApp (parShift defs c (UCaseR s alts) pf) (parShift defs c a pa)
shiftApp defs c (UFix b) a (PApp pf pa) = PApp (parShift defs c (UFix b) pf) (parShift defs c a pa)

-- | 'parShift' for a match.
shiftCase :: foreach (defs :: NewDefs) (c :: Nat) (s :: U) (alts :: List U) -> Par defs (UCase s alts) b -> Par defs (shiftU c (UCase s alts)) (shiftU c b)
shiftCase defs c (UCon d i as) alts (PMatch pas palts) = case parTargets defs as pas of
    IsUs as' Refl -> case parTargets defs alts palts of
        IsUs alts' Refl -> case shiftApplyU c (nthU alts' i) as' of
            Refl -> case shiftNthU c alts' i of
                Refl -> PMatch (parShifts defs c as pas) (parShifts defs c alts palts)
shiftCase defs c (UCon d i as) alts (PCase ps palts) = PCase (parShift defs c (UCon d i as) ps) (parShifts defs c alts palts)
shiftCase defs c (UVar x) alts (PCase ps palts) = PCase (parShift defs c (UVar x) ps) (parShifts defs c alts palts)
shiftCase defs c (ULam b) alts (PCase ps palts) = PCase (parShift defs c (ULam b) ps) (parShifts defs c alts palts)
shiftCase defs c (UApp f a) alts (PCase ps palts) = PCase (parShift defs c (UApp f a) ps) (parShifts defs c alts palts)
shiftCase defs c (UNode t d as) alts (PCase ps palts) = PCase (parShift defs c (UNode t d as) ps) (parShifts defs c alts palts)
shiftCase defs c (UBind b) alts (PCase ps palts) = PCase (parShift defs c (UBind b) ps) (parShifts defs c alts palts)
shiftCase defs c (UCase s' alts') alts (PCase ps palts) = PCase (parShift defs c (UCase s' alts') ps) (parShifts defs c alts palts)
shiftCase defs c (UCaseR s' alts') alts (PCase ps palts) = PCase (parShift defs c (UCaseR s' alts') ps) (parShifts defs c alts palts)
shiftCase defs c (UFix b) alts (PCase ps palts) = PCase (parShift defs c (UFix b) ps) (parShifts defs c alts palts)

-- | 'parShift' for a retained match.
shiftCaseR :: foreach (defs :: NewDefs) (c :: Nat) (s :: U) (alts :: List U) -> Par defs (UCaseR s alts) b -> Par defs (shiftU c (UCaseR s alts)) (shiftU c b)
shiftCaseR defs c (UCon d i as) alts (PMatchR pas palts) = case parTargets defs as pas of
    IsUs as' Refl -> case parTargets defs alts palts of
        IsUs alts' Refl -> case shiftApplyU c (nthU alts' i) as' of
            Refl -> case shiftNthU c alts' i of
                Refl -> PMatchR (parShifts defs c as pas) (parShifts defs c alts palts)
shiftCaseR defs c (UCon d i as) alts (PCaseR ps palts) = PCaseR (parShift defs c (UCon d i as) ps) (parShifts defs c alts palts)
shiftCaseR defs c (UVar x) alts (PCaseR ps palts) = PCaseR (parShift defs c (UVar x) ps) (parShifts defs c alts palts)
shiftCaseR defs c (ULam b) alts (PCaseR ps palts) = PCaseR (parShift defs c (ULam b) ps) (parShifts defs c alts palts)
shiftCaseR defs c (UApp f a) alts (PCaseR ps palts) = PCaseR (parShift defs c (UApp f a) ps) (parShifts defs c alts palts)
shiftCaseR defs c (UNode t d as) alts (PCaseR ps palts) = PCaseR (parShift defs c (UNode t d as) ps) (parShifts defs c alts palts)
shiftCaseR defs c (UBind b) alts (PCaseR ps palts) = PCaseR (parShift defs c (UBind b) ps) (parShifts defs c alts palts)
shiftCaseR defs c (UCase s' alts') alts (PCaseR ps palts) = PCaseR (parShift defs c (UCase s' alts') ps) (parShifts defs c alts palts)
shiftCaseR defs c (UCaseR s' alts') alts (PCaseR ps palts) = PCaseR (parShift defs c (UCaseR s' alts') ps) (parShifts defs c alts palts)
shiftCaseR defs c (UFix b) alts (PCaseR ps palts) = PCaseR (parShift defs c (UFix b) ps) (parShifts defs c alts palts)

-- | 'parShift' on a list.
parShifts :: foreach (defs :: NewDefs) (c :: Nat) (as :: List U) -> Pars defs as bs -> Pars defs (shiftUs c as) (shiftUs c bs)
parShifts _ _ [] PNil = PNil
parShifts defs c (a : as) (PCons p ps) = PCons (parShift defs c a p) (parShifts defs c as ps)

{- | Substitution in parallel (Lemma C.51 of the thesis): reductions of the
replacement and of the term give a reduction of the substitution.
-}
parSubst :: foreach (defs :: NewDefs) (c :: Nat) (s :: U) -> Par defs s s' -> foreach (a :: U) -> Par defs a a' -> Par defs (substU c s a) (substU c s' a')
parSubst _ c s ps (UVar x) PVar = parVar s ps (thick c x)
parSubst defs c s ps (ULam b) (PLam p) = PLam (parSubst defs (Succ c) (shiftU Zero s) (parShift defs Zero s ps) b p)
parSubst defs c s ps (UApp f a) p = substApp defs c s ps f a p
parSubst defs c s ps (UCon _ _ as) (PCon pas) = PCon (parSubsts defs c s ps as pas)
parSubst defs c s ps (UNode _ _ as) (PNode pas) = PNode (parSubsts defs c s ps as pas)
parSubst defs c s ps (UNode Zero _ as) (PNew l pas) = case lookupDefU defs l of
    IsU body -> case parTarget defs s ps of
        IsU s' -> case parTargets defs as pas of
            IsUs as' Refl -> case substSubstParamsU c s' as' body of
                Refl -> PNew l (parSubsts defs c s ps as pas)
parSubst defs c s ps (UBind b) (PBind p) = PBind (parSubst defs (Succ c) (shiftU Zero s) (parShift defs Zero s ps) b p)
parSubst defs c s ps (UCase s0 alts) p = substCase defs c s ps s0 alts p
parSubst defs c s ps (UCaseR s0 alts) p = substCaseR defs c s ps s0 alts p
parSubst defs c s ps (UFix b) (PFix p) = PFix (parSubst defs (Succ c) (shiftU Zero s) (parShift defs Zero s ps) b p)
parSubst defs c s ps (UFix b) (PUnroll p) = case parTarget defs s ps of
    IsU s' -> case parTarget defs b p of
        IsU b' -> case substSubstU Zero c LeZero s' (UFix b') b' of
            Refl -> PUnroll (parSubst defs (Succ c) (shiftU Zero s) (parShift defs Zero s ps) b p)

-- | The variable case of 'parSubst'.
parVar :: foreach (s :: U) -> Par defs s s' -> foreach (m :: Maybe Nat) -> Par defs (substVarU s m) (substVarU s' m)
parVar _ ps Nothing = ps
parVar _ _ (Just _) = PVar

-- | 'parSubst' for an application.
substApp ::
    foreach (defs :: NewDefs) (c :: Nat) (s :: U) ->
    Par defs s s' ->
    foreach (f :: U) (a :: U) ->
    Par defs (UApp f a) b ->
    Par defs (substU c s (UApp f a)) (substU c s' b)
substApp defs c s ps (ULam b) a (PBeta pb pa) = case parTarget defs s ps of
    IsU s' -> case parTarget defs b pb of
        IsU b' -> case parTarget defs a pa of
            IsU a' -> case substSubstU Zero c LeZero s' a' b' of
                Refl -> PBeta (parSubst defs (Succ c) (shiftU Zero s) (parShift defs Zero s ps) b pb) (parSubst defs c s ps a pa)
substApp defs c s ps (ULam b) a (PApp pf pa) = PApp (parSubst defs c s ps (ULam b) pf) (parSubst defs c s ps a pa)
substApp defs c s ps (UVar x) a (PApp pf pa) = PApp (parSubst defs c s ps (UVar x) pf) (parSubst defs c s ps a pa)
substApp defs c s ps (UApp g h) a (PApp pf pa) = PApp (parSubst defs c s ps (UApp g h) pf) (parSubst defs c s ps a pa)
substApp defs c s ps (UCon d i as) a (PApp pf pa) = PApp (parSubst defs c s ps (UCon d i as) pf) (parSubst defs c s ps a pa)
substApp defs c s ps (UNode t d as) a (PApp pf pa) = PApp (parSubst defs c s ps (UNode t d as) pf) (parSubst defs c s ps a pa)
substApp defs c s ps (UBind b) a (PApp pf pa) = PApp (parSubst defs c s ps (UBind b) pf) (parSubst defs c s ps a pa)
substApp defs c s ps (UCase s0 alts) a (PApp pf pa) = PApp (parSubst defs c s ps (UCase s0 alts) pf) (parSubst defs c s ps a pa)
substApp defs c s ps (UCaseR s0 alts) a (PApp pf pa) = PApp (parSubst defs c s ps (UCaseR s0 alts) pf) (parSubst defs c s ps a pa)
substApp defs c s ps (UFix b) a (PApp pf pa) = PApp (parSubst defs c s ps (UFix b) pf) (parSubst defs c s ps a pa)

-- | 'parSubst' for a match.
substCase ::
    foreach (defs :: NewDefs) (c :: Nat) (s :: U) ->
    Par defs s s' ->
    foreach (s0 :: U) (alts :: List U) ->
    Par defs (UCase s0 alts) b ->
    Par defs (substU c s (UCase s0 alts)) (substU c s' b)
substCase defs c s ps (UCon d i as) alts (PMatch pas palts) = case parTarget defs s ps of
    IsU s' -> case parTargets defs as pas of
        IsUs as' Refl -> case parTargets defs alts palts of
            IsUs alts' Refl -> case substApplyU c s' (nthU alts' i) as' of
                Refl -> case substNthU c s' alts' i of
                    Refl -> PMatch (parSubsts defs c s ps as pas) (parSubsts defs c s ps alts palts)
substCase defs c s ps (UCon d i as) alts (PCase p palts) = PCase (parSubst defs c s ps (UCon d i as) p) (parSubsts defs c s ps alts palts)
substCase defs c s ps (UVar x) alts (PCase p palts) = PCase (parSubst defs c s ps (UVar x) p) (parSubsts defs c s ps alts palts)
substCase defs c s ps (ULam b) alts (PCase p palts) = PCase (parSubst defs c s ps (ULam b) p) (parSubsts defs c s ps alts palts)
substCase defs c s ps (UApp f a) alts (PCase p palts) = PCase (parSubst defs c s ps (UApp f a) p) (parSubsts defs c s ps alts palts)
substCase defs c s ps (UNode t d as) alts (PCase p palts) = PCase (parSubst defs c s ps (UNode t d as) p) (parSubsts defs c s ps alts palts)
substCase defs c s ps (UBind b) alts (PCase p palts) = PCase (parSubst defs c s ps (UBind b) p) (parSubsts defs c s ps alts palts)
substCase defs c s ps (UCase s1 alts1) alts (PCase p palts) = PCase (parSubst defs c s ps (UCase s1 alts1) p) (parSubsts defs c s ps alts palts)
substCase defs c s ps (UCaseR s1 alts1) alts (PCase p palts) = PCase (parSubst defs c s ps (UCaseR s1 alts1) p) (parSubsts defs c s ps alts palts)
substCase defs c s ps (UFix b) alts (PCase p palts) = PCase (parSubst defs c s ps (UFix b) p) (parSubsts defs c s ps alts palts)

-- | 'parSubst' for a retained match.
substCaseR ::
    foreach (defs :: NewDefs) (c :: Nat) (s :: U) ->
    Par defs s s' ->
    foreach (s0 :: U) (alts :: List U) ->
    Par defs (UCaseR s0 alts) b ->
    Par defs (substU c s (UCaseR s0 alts)) (substU c s' b)
substCaseR defs c s ps (UCon d i as) alts (PMatchR pas palts) = case parTarget defs s ps of
    IsU s' -> case parTargets defs as pas of
        IsUs as' Refl -> case parTargets defs alts palts of
            IsUs alts' Refl -> case substApplyU c s' (nthU alts' i) as' of
                Refl -> case substNthU c s' alts' i of
                    Refl -> PMatchR (parSubsts defs c s ps as pas) (parSubsts defs c s ps alts palts)
substCaseR defs c s ps (UCon d i as) alts (PCaseR p palts) = PCaseR (parSubst defs c s ps (UCon d i as) p) (parSubsts defs c s ps alts palts)
substCaseR defs c s ps (UVar x) alts (PCaseR p palts) = PCaseR (parSubst defs c s ps (UVar x) p) (parSubsts defs c s ps alts palts)
substCaseR defs c s ps (ULam b) alts (PCaseR p palts) = PCaseR (parSubst defs c s ps (ULam b) p) (parSubsts defs c s ps alts palts)
substCaseR defs c s ps (UApp f a) alts (PCaseR p palts) = PCaseR (parSubst defs c s ps (UApp f a) p) (parSubsts defs c s ps alts palts)
substCaseR defs c s ps (UNode t d as) alts (PCaseR p palts) = PCaseR (parSubst defs c s ps (UNode t d as) p) (parSubsts defs c s ps alts palts)
substCaseR defs c s ps (UBind b) alts (PCaseR p palts) = PCaseR (parSubst defs c s ps (UBind b) p) (parSubsts defs c s ps alts palts)
substCaseR defs c s ps (UCase s1 alts1) alts (PCaseR p palts) = PCaseR (parSubst defs c s ps (UCase s1 alts1) p) (parSubsts defs c s ps alts palts)
substCaseR defs c s ps (UCaseR s1 alts1) alts (PCaseR p palts) = PCaseR (parSubst defs c s ps (UCaseR s1 alts1) p) (parSubsts defs c s ps alts palts)
substCaseR defs c s ps (UFix b) alts (PCaseR p palts) = PCaseR (parSubst defs c s ps (UFix b) p) (parSubsts defs c s ps alts palts)

-- | 'parSubst' on a list.
parSubsts :: foreach (defs :: NewDefs) (c :: Nat) (s :: U) -> Par defs s s' -> foreach (as :: List U) -> Pars defs as as' -> Pars defs (substUs c s as) (substUs c s' as')
parSubsts _ _ _ _ [] PNil = PNil
parSubsts defs c s ps (a : as) (PCons p pas) = PCons (parSubst defs c s ps a p) (parSubsts defs c s ps as pas)

-- | Parallel reductions of parameter arguments lift through 'substParamsU'.
parSubstParamsU ::
    foreach (defs :: NewDefs) (as :: List U) ->
    Pars defs as bs ->
    foreach (u :: U) ->
    Par defs (substParamsU as u) (substParamsU bs u)
parSubstParamsU _ _ pas (UVar x) = parNth pas x
parSubstParamsU defs as pas (ULam b) = PLam (parSubstParamsU defs (UVar Zero : shiftUs Zero as) (PCons PVar (parShifts defs Zero as pas)) b)
parSubstParamsU defs as pas (UApp f a) = PApp (parSubstParamsU defs as pas f) (parSubstParamsU defs as pas a)
parSubstParamsU defs as pas (UCon _ _ us) = PCon (parSubstParamsUs defs as pas us)
parSubstParamsU defs as pas (UNode _ _ us) = PNode (parSubstParamsUs defs as pas us)
parSubstParamsU defs as pas (UBind b) = PBind (parSubstParamsU defs (UVar Zero : shiftUs Zero as) (PCons PVar (parShifts defs Zero as pas)) b)
parSubstParamsU defs as pas (UCase s alts) = PCase (parSubstParamsU defs as pas s) (parSubstParamsUs defs as pas alts)
parSubstParamsU defs as pas (UCaseR s alts) = PCaseR (parSubstParamsU defs as pas s) (parSubstParamsUs defs as pas alts)
parSubstParamsU defs as pas (UFix b) = PFix (parSubstParamsU defs (UVar Zero : shiftUs Zero as) (PCons PVar (parShifts defs Zero as pas)) b)

-- | 'parSubstParamsU' on a list.
parSubstParamsUs ::
    foreach (defs :: NewDefs) (as :: List U) ->
    Pars defs as bs ->
    foreach (us :: List U) ->
    Pars defs (substParamsUs as us) (substParamsUs bs us)
parSubstParamsUs _ _ _ [] = PNil
parSubstParamsUs defs as pas (u : us) = PCons (parSubstParamsU defs as pas u) (parSubstParamsUs defs as pas us)

-- | The complete development: every redex (and one layer of every newtype) in parallel.
dev :: NewDefs -> U -> U
dev _ (UVar x) = UVar x
dev defs (ULam b) = ULam (dev defs b)
dev defs (UApp f a) = devApp defs f (dev defs a)
dev defs (UCon d i as) = UCon d i (devs defs as)
dev defs (UNode t d as) = devTag defs t d as
dev defs (UBind b) = UBind (dev defs b)
dev defs (UCase s alts) = devCase defs s (devs defs alts)
dev defs (UCaseR s alts) = devCaseR defs s (devs defs alts)
dev defs (UFix b) = substU Zero (UFix (dev defs b)) (dev defs b)

-- | 'dev' of a 'UNode' by its tag.
devTag :: NewDefs -> Nat -> Nat -> List U -> U
devTag defs Zero d as = devNode d (devs defs as) (nthMay defs d)
devTag defs (Succ t) d as = UNode (Succ t) d (devs defs as)

-- | 'dev' of a tag-0 'UNode' by its declaration entry in @defs@.
devNode :: Nat -> List U -> Maybe (Maybe U) -> U
devNode d as Nothing = UNode Zero d as
devNode d as (Just Nothing) = UNode Zero d as
devNode _ as (Just (Just body)) = substParamsU as body

-- | 'dev' of an application, with the development of the argument.
devApp :: NewDefs -> U -> U -> U
devApp defs (ULam b) a' = substU Zero a' (dev defs b)
devApp _ (UVar x) a' = UApp (UVar x) a'
devApp defs (UApp f g) a' = UApp (dev defs (UApp f g)) a'
devApp defs (UCon d i as) a' = UApp (UCon d i (devs defs as)) a'
devApp defs (UNode t d as) a' = UApp (devTag defs t d as) a'
devApp defs (UBind b) a' = UApp (UBind (dev defs b)) a'
devApp defs (UCase s alts) a' = UApp (dev defs (UCase s alts)) a'
devApp defs (UCaseR s alts) a' = UApp (dev defs (UCaseR s alts)) a'
devApp defs (UFix b) a' = UApp (dev defs (UFix b)) a'

-- | 'dev' of a match, with the development of the alternatives.
devCase :: NewDefs -> U -> List U -> U
devCase defs (UCon _ i as) alts' = applyU (nthU alts' i) (devs defs as)
devCase _ (UVar x) alts' = UCase (UVar x) alts'
devCase defs (ULam b) alts' = UCase (ULam (dev defs b)) alts'
devCase defs (UApp f a) alts' = UCase (dev defs (UApp f a)) alts'
devCase defs (UNode t d as) alts' = UCase (devTag defs t d as) alts'
devCase defs (UBind b) alts' = UCase (UBind (dev defs b)) alts'
devCase defs (UCase s alts) alts' = UCase (dev defs (UCase s alts)) alts'
devCase defs (UCaseR s alts) alts' = UCase (dev defs (UCaseR s alts)) alts'
devCase defs (UFix b) alts' = UCase (dev defs (UFix b)) alts'

-- | 'dev' of a retained match, with the development of the alternatives.
devCaseR :: NewDefs -> U -> List U -> U
devCaseR defs (UCon _ i as) alts' = UApp (applyU (nthU alts' i) (devs defs as)) (UNode Zero Zero [])
devCaseR _ (UVar x) alts' = UCaseR (UVar x) alts'
devCaseR defs (ULam b) alts' = UCaseR (ULam (dev defs b)) alts'
devCaseR defs (UApp f a) alts' = UCaseR (dev defs (UApp f a)) alts'
devCaseR defs (UNode t d as) alts' = UCaseR (devTag defs t d as) alts'
devCaseR defs (UBind b) alts' = UCaseR (UBind (dev defs b)) alts'
devCaseR defs (UCase s alts) alts' = UCaseR (dev defs (UCase s alts)) alts'
devCaseR defs (UCaseR s alts) alts' = UCaseR (dev defs (UCaseR s alts)) alts'
devCaseR defs (UFix b) alts' = UCaseR (dev defs (UFix b)) alts'

-- | 'dev' on a list.
devs :: NewDefs -> List U -> List U
devs _ [] = []
devs defs (a : as) = dev defs a : devs defs as

-- | Classification of entry @d@ in @defs@, for 'triangleNode0'.
type DefAt :: NewDefs -> Nat -> Type
data DefAt defs d where
    DefNone :: nthMay defs d :~: Nothing -> DefAt defs d
    DefData :: Lookup defs d Nothing -> nthMay defs d :~: Just Nothing -> DefAt defs d
    DefNew :: foreach (body :: U) -> Lookup defs d (Just body) -> nthMay defs d :~: Just (Just body) -> DefAt defs d

-- | Classify entry @d@ of @defs@.
defAt :: foreach (defs :: NewDefs) (d :: Nat) -> DefAt defs d
defAt [] _ = DefNone Refl
defAt (Nothing : _) Zero = DefData Here Refl
defAt (Just body : _) Zero = DefNew body Here Refl
defAt (_ : defs) (Succ d) = case defAt defs d of
    DefNone eq -> DefNone eq
    DefData l eq -> DefData (There l) eq
    DefNew body l eq -> DefNew body (There l) eq

-- | The triangle property: a reduction reaches the complete development.
triangle :: foreach (defs :: NewDefs) (a :: U) -> Par defs a b -> Par defs b (dev defs a)
triangle _ (UVar _) PVar = PVar
triangle defs (ULam b) (PLam p) = PLam (triangle defs b p)
triangle defs (UApp f a) p = triangleApp defs f a p
triangle defs (UCon _ _ as) (PCon ps) = PCon (triangles defs as ps)
triangle defs (UNode t d as) p = triangleNode defs t d as p
triangle defs (UBind b) (PBind p) = PBind (triangle defs b p)
triangle defs (UCase s alts) p = triangleCase defs s alts p
triangle defs (UCaseR s alts) p = triangleCaseR defs s alts p
triangle defs (UFix b) (PFix p) = PUnroll (triangle defs b p)
triangle defs (UFix b) (PUnroll p) = case parTarget defs b p of
    IsU b' -> parSubst defs Zero (UFix b') (PFix (triangle defs b p)) b' (triangle defs b p)

-- | 'triangle' for a 'UNode'.
triangleNode :: foreach (defs :: NewDefs) (t :: Nat) (d :: Nat) (as :: List U) -> Par defs (UNode t d as) b -> Par defs b (devTag defs t d as)
triangleNode defs Zero d as (PNode ps) = case defAt defs d of
    DefNone Refl -> PNode (triangles defs as ps)
    DefData _ Refl -> PNode (triangles defs as ps)
    DefNew _ l Refl -> PNew l (triangles defs as ps)
triangleNode defs Zero _ as (PNew l ps) = case lookupDefU defs l of
    IsU body -> case lookupNthMay l of
        Refl -> case parTargets defs as ps of
            IsUs as' Refl -> parSubstParamsU defs as' (triangles defs as ps) body
triangleNode defs (Succ _) _ as (PNode ps) = PNode (triangles defs as ps)

{- | 'triangle' for an application. The helper matches the head of the
application with one equation for each constructor: a dependent case on
the head does not compile with the impossible alternatives
(repros/DepMatchApp.hs).
-}
triangleApp :: foreach (defs :: NewDefs) (f :: U) (a :: U) -> Par defs (UApp f a) b -> Par defs b (devApp defs f (dev defs a))
triangleApp defs (ULam b) a (PApp pf pa) = case pf of
    PLam pb -> PBeta (triangle defs b pb) (triangle defs a pa)
triangleApp defs (ULam b) a (PBeta pb pa) = case parTarget defs a pa of
    IsU a' -> case parTarget defs b pb of
        IsU b' -> parSubst defs Zero a' (triangle defs a pa) b' (triangle defs b pb)
triangleApp defs (UVar x) a (PApp pf pa) = PApp (triangle defs (UVar x) pf) (triangle defs a pa)
triangleApp defs (UApp g h) a (PApp pf pa) = PApp (triangle defs (UApp g h) pf) (triangle defs a pa)
triangleApp defs (UCon d i as) a (PApp pf pa) = PApp (triangle defs (UCon d i as) pf) (triangle defs a pa)
triangleApp defs (UNode t d as) a (PApp pf pa) = PApp (triangle defs (UNode t d as) pf) (triangle defs a pa)
triangleApp defs (UBind b) a (PApp pf pa) = PApp (triangle defs (UBind b) pf) (triangle defs a pa)
triangleApp defs (UCase s alts) a (PApp pf pa) = PApp (triangle defs (UCase s alts) pf) (triangle defs a pa)
triangleApp defs (UCaseR s alts) a (PApp pf pa) = PApp (triangle defs (UCaseR s alts) pf) (triangle defs a pa)
triangleApp defs (UFix b) a (PApp pf pa) = PApp (triangle defs (UFix b) pf) (triangle defs a pa)

-- | 'triangle' for a match.
triangleCase :: foreach (defs :: NewDefs) (s :: U) (alts :: List U) -> Par defs (UCase s alts) b -> Par defs b (devCase defs s (devs defs alts))
triangleCase defs (UCon _ i as) alts (PCase ps palts) = case ps of
    PCon pas -> PMatch (triangles defs as pas) (triangles defs alts palts)
triangleCase defs (UCon _ i as) alts (PMatch pas palts) = parApply (parNth (triangles defs alts palts) i) (triangles defs as pas)
triangleCase defs (UVar x) alts (PCase ps palts) = PCase (triangle defs (UVar x) ps) (triangles defs alts palts)
triangleCase defs (ULam b) alts (PCase ps palts) = PCase (triangle defs (ULam b) ps) (triangles defs alts palts)
triangleCase defs (UApp f a) alts (PCase ps palts) = PCase (triangle defs (UApp f a) ps) (triangles defs alts palts)
triangleCase defs (UNode t d as) alts (PCase ps palts) = PCase (triangle defs (UNode t d as) ps) (triangles defs alts palts)
triangleCase defs (UBind b) alts (PCase ps palts) = PCase (triangle defs (UBind b) ps) (triangles defs alts palts)
triangleCase defs (UCase s0 alts0) alts (PCase ps palts) = PCase (triangle defs (UCase s0 alts0) ps) (triangles defs alts palts)
triangleCase defs (UCaseR s0 alts0) alts (PCase ps palts) = PCase (triangle defs (UCaseR s0 alts0) ps) (triangles defs alts palts)
triangleCase defs (UFix b) alts (PCase ps palts) = PCase (triangle defs (UFix b) ps) (triangles defs alts palts)

-- | 'triangle' for a retained match.
triangleCaseR :: foreach (defs :: NewDefs) (s :: U) (alts :: List U) -> Par defs (UCaseR s alts) b -> Par defs b (devCaseR defs s (devs defs alts))
triangleCaseR defs (UCon _ i as) alts (PCaseR ps palts) = case ps of
    PCon pas -> PMatchR (triangles defs as pas) (triangles defs alts palts)
triangleCaseR defs (UCon _ i as) alts (PMatchR pas palts) = PApp (parApply (parNth (triangles defs alts palts) i) (triangles defs as pas)) (PNode PNil)
triangleCaseR defs (UVar x) alts (PCaseR ps palts) = PCaseR (triangle defs (UVar x) ps) (triangles defs alts palts)
triangleCaseR defs (ULam b) alts (PCaseR ps palts) = PCaseR (triangle defs (ULam b) ps) (triangles defs alts palts)
triangleCaseR defs (UApp f a) alts (PCaseR ps palts) = PCaseR (triangle defs (UApp f a) ps) (triangles defs alts palts)
triangleCaseR defs (UNode t d as) alts (PCaseR ps palts) = PCaseR (triangle defs (UNode t d as) ps) (triangles defs alts palts)
triangleCaseR defs (UBind b) alts (PCaseR ps palts) = PCaseR (triangle defs (UBind b) ps) (triangles defs alts palts)
triangleCaseR defs (UCase s0 alts0) alts (PCaseR ps palts) = PCaseR (triangle defs (UCase s0 alts0) ps) (triangles defs alts palts)
triangleCaseR defs (UCaseR s0 alts0) alts (PCaseR ps palts) = PCaseR (triangle defs (UCaseR s0 alts0) ps) (triangles defs alts palts)
triangleCaseR defs (UFix b) alts (PCaseR ps palts) = PCaseR (triangle defs (UFix b) ps) (triangles defs alts palts)

-- | 'triangle' on a list.
triangles :: foreach (defs :: NewDefs) (as :: List U) -> Pars defs as bs -> Pars defs bs (devs defs as)
triangles _ [] PNil = PNil
triangles defs (a : as) (PCons p ps) = PCons (triangle defs a p) (triangles defs as ps)

-- | Many reduction steps.
type ParStar :: NewDefs -> U -> U -> Type
data ParStar defs a b where
    PSNone :: ParStar defs a a
    PSMore :: Par defs a b -> ParStar defs b c -> ParStar defs a c

-- | Many reduction steps of each term of a list.
type StarArgs :: NewDefs -> List U -> List U -> Type
data StarArgs defs as bs where
    SANil :: StarArgs defs [] []
    SACons :: ParStar defs a b -> StarArgs defs as bs -> StarArgs defs (a : as) (b : bs)

-- | Two terms with a common reduct.
type Join :: NewDefs -> U -> U -> Type
data Join defs a b where
    Join :: ParStar defs a u -> ParStar defs b u -> Join defs a b

-- | Two lists with a common reduct, term by term.
type JoinArgs :: NewDefs -> List U -> List U -> Type
data JoinArgs defs as bs where
    JANil :: JoinArgs defs [] []
    JACons :: Join defs a b -> JoinArgs defs as bs -> JoinArgs defs (a : as) (b : bs)

-- | The target of many steps.
starTarget :: foreach (defs :: NewDefs) (a :: U) -> ParStar defs a b -> IsU b
starTarget _ a PSNone = IsU a
starTarget defs a (PSMore p rest) = case parTarget defs a p of
    IsU b -> starTarget defs b rest

-- | Steps, then more steps.
starAppend :: ParStar defs a b -> ParStar defs b c -> ParStar defs a c
starAppend PSNone s = s
starAppend (PSMore p rest) s = PSMore p (starAppend rest s)

-- | The result of 'strip'.
type Strip :: NewDefs -> U -> U -> Type
data Strip defs b c where
    Strip :: ParStar defs b d -> Par defs c d -> Strip defs b c

-- | One step against many steps (the strip lemma).
strip :: foreach (defs :: NewDefs) (a :: U) -> Par defs a b -> ParStar defs a c -> Strip defs b c
strip _ _ p PSNone = Strip PSNone p
strip defs a p (PSMore q rest) = case parTarget defs a q of
    IsU a1 -> case strip defs a1 (triangle defs a q) rest of
        Strip s r -> Strip (PSMore (triangle defs a p) s) r

-- | Confluence: two sequences of steps from a term meet.
confluence :: foreach (defs :: NewDefs) (a :: U) -> ParStar defs a b -> ParStar defs a c -> Join defs b c
confluence _ _ PSNone q = Join q PSNone
confluence defs a (PSMore p rest) q = case parTarget defs a p of
    IsU a1 -> case strip defs a p q of
        Strip s r -> case confluence defs a1 rest s of
            Join x y -> Join x (PSMore r y)

-- | Every term joins itself.
joinRefl :: Join defs a a
joinRefl = Join PSNone PSNone

-- | Joinability is symmetric.
joinSym :: Join defs a b -> Join defs b a
joinSym (Join x y) = Join y x

-- | Joinability is transitive, by confluence at the middle term.
joinTrans :: foreach (defs :: NewDefs) (b :: U) -> Join defs a b -> Join defs b c -> Join defs a c
joinTrans defs b (Join x y) (Join z w) = case confluence defs b y z of
    Join p q -> Join (starAppend x p) (starAppend w q)

-- | A term joins its reduct.
joinStep :: Par defs a b -> Join defs a b
joinStep p = Join (PSMore p PSNone) PSNone

-- | Many parallel steps on a list of terms.
type ParsStar :: NewDefs -> List U -> List U -> Type
data ParsStar defs as bs where
    PSSNone :: ParsStar defs as as
    PSSMore :: Pars defs as bs -> ParsStar defs bs cs -> ParsStar defs as cs

-- | Append two list-reduction sequences.
parsStarAppend :: ParsStar defs as bs -> ParsStar defs bs cs -> ParsStar defs as cs
parsStarAppend PSSNone s = s
parsStarAppend (PSSMore p rest) s = PSSMore p (parsStarAppend rest s)

-- | Steps of the head of a list.
parsStarHead :: foreach (as :: List U) -> ParStar defs a b -> ParsStar defs (a : as) (b : as)
parsStarHead _ PSNone = PSSNone
parsStarHead as (PSMore p rest) = PSSMore (PCons p (parRefls as)) (parsStarHead as rest)

-- | Steps of the tail of a list.
parsStarTail :: foreach (b :: U) -> ParsStar defs as bs -> ParsStar defs (b : as) (b : bs)
parsStarTail _ PSSNone = PSSNone
parsStarTail b (PSSMore ps rest) = PSSMore (PCons (parRefl b) ps) (parsStarTail b rest)

-- | Combine element-wise reductions into a list reduction.
starArgsToPars :: foreach (defs :: NewDefs) (as :: List U) -> StarArgs defs as bs -> ParsStar defs as bs
starArgsToPars _ [] SANil = PSSNone
starArgsToPars defs (a : as) (SACons s ss) = case starTarget defs a s of
    IsU b -> parsStarAppend (parsStarHead as s) (parsStarTail b (starArgsToPars defs as ss))

-- | Lift a list reduction to a former.
parsStarNode :: ParsStar defs as bs -> ParStar defs (UNode t d as) (UNode t d bs)
parsStarNode PSSNone = PSNone
parsStarNode (PSSMore ps rest) = PSMore (PNode ps) (parsStarNode rest)

-- | Lift a list reduction to a constructor.
parsStarCon :: ParsStar defs as bs -> ParStar defs (UCon d i as) (UCon d i bs)
parsStarCon PSSNone = PSNone
parsStarCon (PSSMore ps rest) = PSMore (PCon ps) (parsStarCon rest)

-- | Steps of the arguments of a former.
liftNode :: foreach (defs :: NewDefs) (t :: Nat) (d :: Nat) (as :: List U) -> StarArgs defs as bs -> ParStar defs (UNode t d as) (UNode t d bs)
liftNode defs _ _ as ss = parsStarNode (starArgsToPars defs as ss)

-- | Steps of the arguments of a constructor.
liftCon :: foreach (defs :: NewDefs) (d :: Nat) (i :: Nat) (as :: List U) -> StarArgs defs as bs -> ParStar defs (UCon d i as) (UCon d i bs)
liftCon defs _ _ as ss = parsStarCon (starArgsToPars defs as ss)

-- | Steps under a binder.
liftBind :: ParStar defs a b -> ParStar defs (UBind a) (UBind b)
liftBind PSNone = PSNone
liftBind (PSMore p rest) = PSMore (PBind p) (liftBind rest)

-- | Joinable arguments give a joinable former.
joinNode :: foreach (defs :: NewDefs) (t :: Nat) (d :: Nat) (as :: List U) (bs :: List U) -> JoinArgs defs as bs -> Join defs (UNode t d as) (UNode t d bs)
joinNode defs t d as bs ja = case splitJoin as bs ja of
    SplitJoin sa sb -> Join (liftNode defs t d as sa) (liftNode defs t d bs sb)

-- | Joinable arguments give a joinable constructor.
joinConArgs :: foreach (defs :: NewDefs) (d :: Nat) (i :: Nat) (as :: List U) (bs :: List U) -> JoinArgs defs as bs -> Join defs (UCon d i as) (UCon d i bs)
joinConArgs defs d i as bs ja = case splitJoin as bs ja of
    SplitJoin sa sb -> Join (liftCon defs d i as sa) (liftCon defs d i bs sb)

-- | Joinable bodies give a joinable binder.
joinBind :: Join defs a b -> Join defs (UBind a) (UBind b)
joinBind (Join x y) = Join (liftBind x) (liftBind y)

-- | Many steps under a shift.
starShift ::
    foreach (defs :: NewDefs) (c :: Nat) (a :: U) ->
    ParStar defs a b ->
    ParStar defs (shiftU c a) (shiftU c b)
starShift _ _ _ PSNone = PSNone
starShift defs c a (PSMore p rest) = case parTarget defs a p of
    IsU a1 -> PSMore (parShift defs c a p) (starShift defs c a1 rest)

-- | Joinability is preserved under shifting both sides.
joinShift ::
    foreach (defs :: NewDefs) (c :: Nat) (a :: U) (b :: U) ->
    Join defs a b ->
    Join defs (shiftU c a) (shiftU c b)
joinShift defs c a b (Join x y) = Join (starShift defs c a x) (starShift defs c b y)

-- | 'joinShift' on lists.
joinArgsShift ::
    foreach (defs :: NewDefs) (c :: Nat) (as :: List U) (bs :: List U) ->
    JoinArgs defs as bs ->
    JoinArgs defs (shiftUs c as) (shiftUs c bs)
joinArgsShift _ _ [] [] JANil = JANil
joinArgsShift defs c (a : as) (b : bs) (JACons j ja) = JACons (joinShift defs c a b j) (joinArgsShift defs c as bs ja)
joinArgsShift _ _ [] (_ : _) ja = case ja of {}
joinArgsShift _ _ (_ : _) [] ja = case ja of {}

-- | Many steps under a substitution.
starSubst ::
    foreach (defs :: NewDefs) (c :: Nat) (s :: U) (a :: U) ->
    ParStar defs a b ->
    ParStar defs (substU c s a) (substU c s b)
starSubst _ _ _ _ PSNone = PSNone
starSubst defs c s a (PSMore p rest) = case parTarget defs a p of
    IsU a1 -> PSMore (parSubst defs c s (parRefl s) a p) (starSubst defs c s a1 rest)

-- | Joinability is preserved under substitution into both sides.
joinSubst ::
    foreach (defs :: NewDefs) (c :: Nat) (s :: U) (a :: U) (b :: U) ->
    Join defs a b ->
    Join defs (substU c s a) (substU c s b)
joinSubst defs c s a b (Join x y) = Join (starSubst defs c s a x) (starSubst defs c s b y)

-- | The common reducts of joinable lists, term by term.
data SplitJoin (defs :: NewDefs) (as :: List U) (bs :: List U) where
    SplitJoin :: StarArgs defs as us -> StarArgs defs bs us -> SplitJoin defs as bs

-- | See 'SplitJoin'.
splitJoin :: foreach (as :: List U) (bs :: List U) -> JoinArgs defs as bs -> SplitJoin defs as bs
splitJoin [] [] JANil = SplitJoin SANil SANil
splitJoin (_ : as) (_ : bs) (JACons (Join x y) ja) = case splitJoin as bs ja of
    SplitJoin sa sb -> SplitJoin (SACons x sa) (SACons y sb)
splitJoin [] (_ : _) ja = case ja of {}
splitJoin (_ : _) [] ja = case ja of {}

-- | Every list joins itself.
joinArgsRefl :: foreach (as :: List U) -> JoinArgs defs as as
joinArgsRefl [] = JANil
joinArgsRefl (_ : as) = JACons joinRefl (joinArgsRefl as)

-- | Steps from a non-newtype former keep its head.
data FromNode (defs :: NewDefs) (t :: Nat) (d :: Nat) (as :: List U) (u :: U) where
    FromNode :: StarArgs defs as bs -> FromNode defs t d as (UNode t d bs)

-- | Steps from a former with a non-zero tag keep its head.
fromNodeSucc :: foreach (defs :: NewDefs) (as :: List U) -> ParStar defs (UNode (Succ t) d as) u -> FromNode defs (Succ t) d as u
fromNodeSucc _ as PSNone = FromNode (starArgsRefl as)
fromNodeSucc defs as (PSMore (PNode ps) rest) = case parTargets defs as ps of
    IsUs bs Refl -> case fromNodeSucc defs bs rest of
        FromNode ss -> FromNode (starArgsCons ps ss)

-- | Steps from a tag-0 former that is an algebraic datatype keep its head.
fromNodeData ::
    foreach (defs :: NewDefs) (as :: List U) ->
    Lookup defs d Nothing ->
    ParStar defs (UNode Zero d as) u ->
    FromNode defs Zero d as u
fromNodeData _ as _ PSNone = FromNode (starArgsRefl as)
fromNodeData defs as ld (PSMore (PNode ps) rest) = case parTargets defs as ps of
    IsUs bs Refl -> case fromNodeData defs bs ld rest of
        FromNode ss -> FromNode (starArgsCons ps ss)
fromNodeData _ _ ld (PSMore (PNew l _) _) = case lookupUnique ld l of {}

-- | No steps of each term.
starArgsRefl :: foreach (as :: List U) -> StarArgs defs as as
starArgsRefl [] = SANil
starArgsRefl (_ : as) = SACons PSNone (starArgsRefl as)

-- | One step of each term, then more steps.
starArgsCons :: Pars defs as bs -> StarArgs defs bs cs -> StarArgs defs as cs
starArgsCons PNil SANil = SANil
starArgsCons (PCons p ps) (SACons s ss) = SACons (PSMore p s) (starArgsCons ps ss)

-- | The result of 'nodeJoinSucc' and 'nodeJoinData'.
data NodeJoin (defs :: NewDefs) (t1 :: Nat) (d1 :: Nat) (as :: List U) (b :: U) where
    NodeJoin :: JoinArgs defs as bs -> NodeJoin defs t d as (UNode t d bs)

-- | Two joinable formers with non-zero tags have the same tag and datum, with joinable arguments.
nodeJoinSucc ::
    foreach (defs :: NewDefs) (as :: List U) (bs :: List U) ->
    Join defs (UNode (Succ t1) d1 as) (UNode (Succ t2) d2 bs) ->
    NodeJoin defs (Succ t1) d1 as (UNode (Succ t2) d2 bs)
nodeJoinSucc defs as bs (Join x y) = case fromNodeSucc defs as x of
    FromNode sa -> case fromNodeSucc defs bs y of
        FromNode sb -> NodeJoin (meetArgs sa sb)

-- | Two joinable algebraic datatype formers have the same datatype, with joinable arguments.
nodeJoinData ::
    foreach (defs :: NewDefs) (as :: List U) (bs :: List U) ->
    Lookup defs d1 Nothing ->
    Lookup defs d2 Nothing ->
    Join defs (UNode Zero d1 as) (UNode Zero d2 bs) ->
    NodeJoin defs Zero d1 as (UNode Zero d2 bs)
nodeJoinData defs as bs l1 l2 (Join x y) = case fromNodeData defs as l1 x of
    FromNode sa -> case fromNodeData defs bs l2 y of
        FromNode sb -> NodeJoin (meetArgs sa sb)

-- | An algebraic datatype former (tag 0, @Nothing@) cannot join a former with a non-zero tag.
nodeJoinDataSucc ::
    foreach (defs :: NewDefs) (as :: List U) (bs :: List U) ->
    Lookup defs d1 Nothing ->
    Join defs (UNode Zero d1 as) (UNode (Succ t2) d2 bs) ->
    a
nodeJoinDataSucc defs as bs l1 (Join x y) = case fromNodeData defs as l1 x of
    FromNode _ -> case fromNodeSucc defs bs y of {}

-- | Steps from a binder keep the binder.
data FromBind (defs :: NewDefs) (a :: U) (u :: U) where
    FromBind :: ParStar defs a b -> FromBind defs a (UBind b)

-- | See 'FromBind'.
fromBind :: ParStar defs (UBind a) u -> FromBind defs a u
fromBind PSNone = FromBind PSNone
fromBind (PSMore (PBind p) rest) = case fromBind rest of
    FromBind s -> FromBind (PSMore p s)

-- | The result of 'bindJoin'.
data BindJoin (defs :: NewDefs) (a :: U) (u :: U) where
    BindJoin :: Join defs a b -> BindJoin defs a (UBind b)

-- | Two joinable binders have joinable bodies.
bindJoin :: Join defs (UBind a) (UBind b) -> Join defs a b
bindJoin (Join x y) = case fromBind x of
    FromBind sa -> case fromBind y of
        FromBind sb -> Join sa sb

-- | Two lists with a common reduct are joinable term by term.
meetArgs :: StarArgs defs as us -> StarArgs defs bs us -> JoinArgs defs as bs
meetArgs SANil SANil = JANil
meetArgs (SACons x sa) (SACons y sb) = JACons (Join x y) (meetArgs sa sb)

-- | Steps from a constructor keep its head.
data FromCon (defs :: NewDefs) (d :: Nat) (i :: Nat) (as :: List U) (u :: U) where
    FromCon :: StarArgs defs as bs -> FromCon defs d i as (UCon d i bs)

-- | See 'FromCon'.
fromCon :: foreach (defs :: NewDefs) (as :: List U) -> ParStar defs (UCon d i as) u -> FromCon defs d i as u
fromCon _ as PSNone = FromCon (starArgsRefl as)
fromCon defs as (PSMore (PCon ps) rest) = case parTargets defs as ps of
    IsUs bs Refl -> case fromCon defs bs rest of
        FromCon ss -> FromCon (starArgsCons ps ss)

-- | The result of 'conJoin'.
data ConJoin (defs :: NewDefs) (d1 :: Nat) (i1 :: Nat) (as :: List U) (b :: U) where
    ConJoin :: JoinArgs defs as bs -> ConJoin defs d i as (UCon d i bs)

{- | Two joinable constructors are the same constructor, with joinable
arguments (Lemma C.72 of the thesis).
-}
conJoin :: foreach (defs :: NewDefs) (as :: List U) (bs :: List U) -> Join defs (UCon d1 i1 as) (UCon d2 i2 bs) -> ConJoin defs d1 i1 as (UCon d2 i2 bs)
conJoin defs as bs (Join x y) = case fromCon defs as x of
    FromCon sa -> case fromCon defs bs y of
        FromCon sb -> ConJoin (meetArgs sa sb)

-- | The terms at a position of two joinable lists are joinable.
joinNth :: JoinArgs defs as bs -> foreach (k :: Nat) -> Join defs (nthU as k) (nthU bs k)
joinNth JANil _ = joinRefl
joinNth (JACons j _) Zero = j
joinNth (JACons _ ja) (Succ k) = joinNth ja k

-- | Joinable arguments of an application give a joinable application.
joinApply :: foreach (defs :: NewDefs) (f :: U) (as :: List U) (bs :: List U) -> JoinArgs defs as bs -> Join defs (applyU f as) (applyU f bs)
joinApply _ _ [] [] JANil = joinRefl
joinApply defs f (a : as) (_ : bs) (JACons (Join x y) ja) = case starTarget defs a x of
    IsU u -> case joinApply defs (UApp f u) as bs ja of
        Join p q -> Join (starAppend (applyStar f as x) p) (starAppend (applyStar f bs y) q)
joinApply _ _ [] (_ : _) ja = case ja of {}
joinApply _ _ (_ : _) [] ja = case ja of {}

-- | Steps of the first argument of an application to many arguments.
applyStar :: foreach (f :: U) (as :: List U) -> ParStar defs a b -> ParStar defs (applyU (UApp f a) as) (applyU (UApp f b) as)
applyStar _ _ PSNone = PSNone
applyStar f as (PSMore p rest) = PSMore (parApply (PApp (parRefl f) p) (parRefls as)) (applyStar f as rest)
